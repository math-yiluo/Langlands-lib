# Differentials of Weyl translates on the ρ-cover

Let \(H\) be the Cartan subgroup of a θ-stable Cartan subalgebra
\(\mathfrak h\), and let \(n\) normalize \(H\). The inverse adjoint action
preserves both \(\mathfrak h\) and the Lie algebra of \(^{0}G\), so
`normalizerCartanZeroAdjointInv` restricts it to
\(\mathfrak h\cap{}^{0}\mathfrak g\).

For connected real points in the sense of `IsConnectedRealPoints`, the lifted
Cartan exponential `rhoCoverExp` intertwines this restricted action with
`rhoCoverWeylHom`. Conjugation intertwines the ordinary Cartan exponentials by
equivariance of the exponential. To compare the lifts at \(Y\), first compare
their base coordinates at \(Y/2\). The cover relation gives equality of the
squares of their second coordinates there. Each lift at \(Y\) is the square of
its value at \(Y/2\), which proves `rhoCoverWeylHom_rhoCoverExp`.

The defining character identity for `IsRhoCoverDifferential` can be tested on
the lifted exponential at the identity. Multiplicativity then gives the
identity at every point of the cover. Applying the exponential comparison
shows that the differential of a translated character is the original
differential composed with the inverse adjoint action. The lift preserves
genuineness since it preserves the relation between the two sheets and is
continuous.

If \(H\) is connected and the translated differential agrees with the original
one on \(\mathfrak h\cap{}^{0}\mathfrak g\), the two genuine characters agree.
The proof uses the surjectivity of the Cartan exponential and the uniqueness
lemma in `RhoCoverCharacterDescent`. These identities follow from the
Weyl lift in `RhoCoverWeylTranslate` and the exponential formula in
`CartanRootCharacterExponential`.
