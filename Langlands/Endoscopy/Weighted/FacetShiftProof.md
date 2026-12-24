# Shifting the origin of a chart by a torus point

`Langlands.Endoscopy.Weighted.Facet.shiftExistence` proves
[`ShiftExistenceStatement`](FacetOriginReduction.md) at all five universe
levels. Write $X = D.X$, $p = \operatorname{char} k$ and
$K = \operatorname{SeparableClosure}(F)$. Assume `WaldspurgerGood N p`,
$\operatorname{rank}_{\mathbb Z} X \leq N$, and that each $v(\alpha)$ for
$\alpha \in R$ has denominator prime to $p$. The proof constructs a point
of the chart's split torus over $K$ satisfying [`Chart.Shift`](FacetOriginModel.md).

## A common grid at depth zero

`exists_tamePoint_of_tame_roots` applies the split vertex theorem
[`tameVertex`](FacetVertexProof.md) to $(v,0)$. Take

$$
e = \prod_{\alpha\in R} \operatorname{den}(v(\alpha)).
$$

This integer is positive and prime to $p$, including when $R$ is empty
and $e=1$. Multiplication by its own denominator sends each root value to
its numerator. Since that denominator divides $e$, `OnGrid.mono` puts the
value in $e^{-1}\mathbb Z$. The depth cut is zero and the root cuts are
$0-v(\alpha)$, so `OnGrid.sub` puts all the cuts on this grid.

Thus every cut is active. The vertex condition `IsVertex` follows directly,
since a direction annihilated by all active cuts is then annihilated by
every cut. This works even when the roots have a common kernel. Under the
prime and rank hypotheses, `tameVertex` yields a linear map
$w:X\to\mathbb Q$ agreeing with $v$ on $R$ and having denominator prime to
$p$ at every character of $X$.

## From exponents to a point

Write $\varpi^s$ for `B.power s` with its proof that the denominator is
prime to $p$. The map $f(\chi)=\varpi^{w(\chi)}$ takes values in $K^\times$
by `TameFrame.power_ne_zero`. It takes sums to products by additivity of
$w$ and [`TameFrame.power_add`](FacetFixedGradeProof.md). The helper
`power_congr` identifies powers with equal exponents using proof
irrelevance for the denominator condition. Lean packages $f$ as a
homomorphism into `Additive (SeparableClosure F)ˣ`.

Precompose $f$ with `C.L.weight.symm` to obtain a homomorphism on the
character lattice of the split torus. By
[`EquivariantCharacterValueDescent.exists_characterValue_eq`](../../GroupScheme/Torus/EquivariantCharacterValueDescent.md),
there is a point $h$ over $K$ realizing this homomorphism. Evaluating at
`C.L.weight` of each root cancels the inverse lattice equivalence and gives

$$
(C.L.\mathrm{weight}(\alpha))(h) = f(\alpha)
  = \varpi^{w(\alpha)} = \varpi^{v(\alpha)}.
$$

Together with the given denominator condition these equalities give
`C.Shift v h`.
