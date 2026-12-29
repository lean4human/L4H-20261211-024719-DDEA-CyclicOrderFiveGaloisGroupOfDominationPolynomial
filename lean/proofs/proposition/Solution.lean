import Target
import Obstruction

open Classical in
theorem DomTrace.identify (n : ℕ) (G : SimpleGraph (Fin n)) :
    let dominates : Finset (Fin n) → Prop :=
      fun S => ∀ v : Fin n, v ∉ S → ∃ u ∈ S, G.Adj v u
    letI : DecidablePred dominates := fun S => Classical.propDecidable (dominates S)
    DomTrace.poly ℚ G = Finset.sum
        (Finset.filter dominates (Finset.powerset (Finset.univ : Finset (Fin n))))
        (fun S => (Polynomial.X : Polynomial ℚ) ^ S.card) := by
  dsimp only
  unfold DomTrace.poly
  apply Finset.sum_congr
  · ext S
    simp only [DomTrace.mem_sets, DomTrace.hit, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_univ, true_and]
    apply forall_congr'
    intro v
    tauto
  · intro S _
    rfl

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  classical
  rintro ⟨n,G,_,eq⟩
  have ban := DomTrace.obstruction G
  have iden := DomTrace.identify n G
  dsimp only at iden
  rw [iden] at ban
  rw [eq] at ban
  exact ban (by decide) ⟨2,rfl⟩
