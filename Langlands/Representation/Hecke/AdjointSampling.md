# Simultaneous finite sampling for a Hecke operator and its adjoint

For an open compact subgroup $K$, `IsCornerSampling` states that a single list of points $g_i$ and coefficients $w_i$ integrates $f(g)a(g)$ for every right $K$-invariant scalar function $a$, where $f$ belongs to the Hecke corner. `FiniteActionSamples.adjoint` replaces these pairs by $(g_i^{-1},\overline{w_i})$.

The construction in `exists_adjoint_cornerSampling` refines the one in `Langlands.Representation.Hecke.FiniteSampling`. Take all scalar functions constant on each intersection $gK\cap Kg$. After multiplication by $f$, the resulting family is uniformly locally constant because the intersections are open, and has common compact support. Apply `finiteSchwartzExpansion` and integrate the finitely many coefficient functions. The family includes both $a(g)$ and $\overline{a(g^{-1})}$ for right $K$-invariant $a$. Conjugating the latter integral and using inversion invariance of Haar measure proves the sampling formula for $f^*(g)=\overline{f(g^{-1})}$.

`IsCornerSampling.action` uses `integratedAction_dual` and algebraic dual separation to compute the corner action in any representation on the fixed vectors of its smooth part. When the representation preserves the inner product, moving the finite translates across the pairing proves adjointness on those vectors.

Suppose $f$ commutes with $f^*$ and its action $T$ satisfies $Tx=cx$. For $y=T^*x-\overline c x$, commutation implies $Ty=cy$. Thus
$$
\langle y,y\rangle=\langle x,Ty\rangle-c\langle x,y\rangle=0.
$$
`adjoint_sum_of_corner_eigenvector` concludes that the inverse sum with conjugated weights acts on $x$ by $\overline c$. This argument uses neither completeness nor a multiplicity assumption.
