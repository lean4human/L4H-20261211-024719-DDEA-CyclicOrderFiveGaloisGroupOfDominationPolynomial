# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Cyclic Galois group of order five for a domination polynomial

## Original statement

    For a finite simple graph $G=(V,E)$, a set $S\subseteq V$ is dominating if every vertex in $V\setminus S$ has a neighbor in $S$. The domination polynomial of $G$ is
    $$D(G,X)=\sum_{\substack{S\subseteq V\\ S\text{ dominates }G}} X^{|S|}.$$
    Let $L_G$ be the splitting field over $\mathbb{Q}$ of $D(G,X)$. Does there exist a finite simple graph $G$ such that
    $$\operatorname{Gal}(L_G/\mathbb{Q})\cong \mathbb{Z}/5\mathbb{Z}\,?$$

## Source or original work

    José Luis Cosme-Álvarez and Adrián Zenteno, On the inverse Galois problem for domination polynomials, arXiv:2611.37797v1 (2026), DOI 10.48550/arXiv.2611.37797. Section 6, the paragraph immediately after Corollary 6.2 on page 16, and Table 1 on page 17.

## Definitions and assumptions

    The graph is undirected, loopless, and has no multiple edges. The vertex count is arbitrary, and disconnected graphs are allowed. The splitting field includes all roots of $D(G,X)$ and has base field $\mathbb{Q}$.
