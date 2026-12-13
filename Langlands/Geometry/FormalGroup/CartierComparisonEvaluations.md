# Reconstructing comparison points from evaluations

Let $k$ be a perfect field of characteristic $p$, with $p$ prime. For a finite
commutative $p$-group scheme $T$ over $k$, write $A$ for its coordinate Hopf
algebra and $M(T)$ for its primitive Witt covectors. As in
`CartierComparisonPoints`, let $D(T)$ be the Witt-linear dual of $M(T)$ with
values in the eventually zero Witt covectors of $k$.

`CartierDual.ComparisonEvaluations` specifies a family of Witt-linear maps

$$
g_T(u) : M(T) \longrightarrow CW(C(p,k)), \qquad u\in D(T),
$$

with values in the full Witt covectors of the fractional series ring. Each map
intertwines Frobenius and Verschiebung. Every series coefficient of the
resulting covector has zero constant term. The assignment is additive in $u$,
detects zero forms and is natural under pullback. For a Teichmüller scalar it
acts by scaling series using a compatible sequence of roots. It carries
`dualV` to dilation. For `dualF`, the series in each covector position is
obtained by evaluating on the Verschiebung of the argument and raising each
series coefficient to the $p$-th power.

## Construction of the points

`ComparisonEvaluations.points` assumes `PrimitiveAffinePointReconstructionStatement`
and the weighted norm condition `HasTrivialPointNorms` over a field extension
$K/k$ for every point realizing the given evaluations. It yields the data of
`ComparisonPoints`. The proof uses the reconstruction hypothesis twice.

1. Over $C(p,k)$, choose the unique point realizing $g_T(u)$. Evaluation on a
   convolution product adds the evaluations, by `DieudonneCovectors.evaluate`.
   Uniqueness thus gives the addition law. Evaluation on the identity is zero,
   which gives detection using the hypothesis on $g_T$. Composition of maps on
   covectors and uniqueness give the scaling, dilation and naturality laws.
2. Over $k$, compose the chosen point with the constant coefficient map. This
   gives zero evaluation by the normalization assumption. Uniqueness for the
   evaluation of the identity point identifies this composite with the counit.

For the `dualF` law, precompose the algebra point with the ring endomorphism
`coordinateVerschiebungRingHom` and postcompose with coefficientwise Frobenius
on the series ring. This composite fixes the base scalars because coordinate
Verschiebung acts by inverse Frobenius on them. On the $j$-th coordinate of a
primitive covector, `verschiebung_coeff_eq_coordinateVerschiebung` identifies
coordinate Verschiebung with the shift to $j+1$. Thus the composite realizes
exactly the evaluation prescribed by the `dualF` law, and uniqueness over
$C(p,k)$ proves the corresponding identity of points.
