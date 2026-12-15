# Induction in stages along the imaginary deformation

`CuspidalInductionStages.deformedPrincipal` replaces the full complex exponent in
cuspidal induction by its imaginary deformation at $t$. For each irreducible Levi
summand, `CuspidalInductionSummands.deformedInduce` makes the corresponding
change to the outer exponent. The auxiliary theorem `deformed_embedding` gives
an isometric intertwiner from this last induction to the deformed principal series.

This is the comparison of `CuspidalStagesEquivalence` with a change of exponents.
The key identity is that restricting the inner exponent to the zero Levi gives
a purely imaginary form. Adding this form commutes with the real-linear operation
$z\mapsto i(\operatorname{Im} z + t\operatorname{Re} z)$. Thus the refinement
parameter of the unchanged inner induction and deformed outer induction agrees
with the deformation of the total parameter. This identity is checked on the
product coordinates from `refinementSplitEquiv`. The split part, nilradical and
coefficient comparisons are independent of $t$. The full Levi refinement
equivalence followed by transport of parabolic and coefficient gives an
isometric equivalence of the deformed inductions. Applying preservation of finite
orthogonal sums to the unchanged Levi decomposition and composing with this
equivalence gives the claimed embedding.
