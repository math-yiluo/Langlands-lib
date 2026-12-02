# Maximal split tori under Weil evaluation

For a finite separable extension \(l/k\) and a connected reductive affine
group \(G\) over \(l\), evaluation of a maximal split torus of \(R_{l/k}(G)\)
gives a maximal split torus of \(G\). This is the torus comparison in
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §9.11,
Proposition 9.11.1(1).

`weilEvaluatedTorus` extends the torus embedding to \(l\) and composes it
with Weil evaluation. To prove that the composite is a closed embedding,
`isMaximalSplitTorus_weilEvaluatedTorus` first writes the split torus as a
product of copies of \(\mathbf G_m\). On each affine test, base change
preserves the unit coordinates of the product. The tensor multiplication
formula for Weil evaluation then identifies the composite with the counit
on the represented functor of lattice characters. The counit's classifying
algebra map is surjective by `AffineWeil.Rank.counit_classify_surjective`,
so the composite is a closed immersion. The equality of split ranks under
Weil restriction and the rank criterion for maximal split subtori give
maximality.

`weilRationalPointsEquiv_map_torus` combines the naturality of rational
scalar extension with `weilEvaluation_rationalExtend` to identify the two
images of a torus point.
