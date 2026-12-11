import Mathlib

def wishpool_target_prop : Prop :=
  ∃ (n : ℕ) (G : SimpleGraph (Fin n)),
    let dominates : Finset (Fin n) → Prop :=
      fun S => ∀ v : Fin n, v ∉ S → ∃ u ∈ S, G.Adj v u
    letI : DecidablePred dominates := fun S => Classical.propDecidable (dominates S)
    let D : Polynomial ℚ :=
      Finset.sum
        (Finset.filter dominates (Finset.powerset (Finset.univ : Finset (Fin n))))
        (fun S => (Polynomial.X : Polynomial ℚ) ^ S.card)
    IsCyclic (Polynomial.Gal D) ∧ Nat.card (Polynomial.Gal D) = 5
