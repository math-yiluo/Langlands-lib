# Descent of the regular Kostant representative

`rationalKostant` proves [the rational descent statement](RationalKostant.md)
under `RationalKostant.Compatible` and `Ngo.GoodCharacteristic` for the
split Levi over \(K=F^{\mathrm{sep}}\). A regular parameter \(b\) is a
Galois-fixed Weyl orbit. Its toral representatives can move under Galois
while the point in the Kostant slice stays fixed. Uniqueness in that slice
gives both descent to \(F\) and independence of the choice of representative.

## From the orbit to the Cartan

Choose a regular toral point \(X\) representing \(b\). In the Levi coordinates
the root discriminant is a unit. The lemma `unit_of_orbit` extends this to
every representative since they agree on the invariant algebra, which
contains the discriminant. In `cartan_of_unit` the toral tangent bijection
recovers a tangent vector from these coordinates.
Evaluating the product of the roots shows that each root evaluates to a
nonzero scalar, so the vector defines a `RegularCartan`.

For \(\sigma\in\operatorname{Gal}(K/F)\), `cartan_transport` identifies the
translate of this vector with the one obtained by changing \(X\) by the
specified action on weights and coefficients. It suffices to evaluate the
tangent on characters, using compatibility of the Levi coordinates with the
action, and then apply injectivity of the toral tangent map. The lemma
`stable` uses fixedness of \(b\) to show that the translated point gives
the same values on the invariant algebra.
By the toral restriction of the characteristic map, the two Cartan vectors
have the same characteristic value.

## Fixedness of the slice point

Choose the characteristic map from the Chevalley restriction isomorphism.
The theorem [`separableKostant`](SeparableKostantProof.md) gives a slice point
\(Y\) and a group element over \(K\) carrying the Cartan vector to \(Y\)
by the adjoint action. Translate
this equality by \(\sigma\). Compatibility of the adjoint action with
coefficient transport and adjoint invariance of the characteristic map show
that \(\sigma Y\) has the same characteristic value as \(Y\).
`KostantGalois.slice` puts \(\sigma Y\) in the same slice. Injectivity of the
section's slice equivalence now gives \(\sigma Y=Y\). The fixed point
equivalence `GeometricLie.fixedEquiv` produces the rational vector \(y\).

## Comparison with each toral representative

`chart` uses the inverse base change equivalences for group points and Lie
vectors. Naturality gives compatibility with the adjoint action. Preservation
of the pinning gives stability of both opposite unipotent subgroups, and the
Cartan calculation gives the required Galois action in this chart.

For each other representative, `common_value` applies `separableKostant`
again. The resulting slice point equals \(Y\) by equality of the invariant
values and injectivity on the slice. The lemma `transporter` takes the
conjugating element through the group equivalence and inverts it.
The result carries the scalar extension of \(y\)
to the image of the toral tangent under the differential of the original
torus inclusion, by naturality of differential base change. Its inverse
carries that Cartan vector back to the extension of \(y\).

If a regular Cartan vector \(z\) with coordinates `L.coordinates X` has
already been chosen, `Represents.chart_of_coordinates` supplies the chart
and `IsKostantValue` for this very \(z\). The toral tangent bijection makes
the tangent component unique once its coordinates agree. The remaining
fields of `RegularCartan` are proofs, so the two Cartan vectors coincide.

Finally, a second rational solution may use another characteristic map.
Uniqueness in Chevalley restriction identifies the two maps. Comparing at the
initial \(X\), slice injectivity gives equality after scalar extension and
injectivity of `GeometricLie.fixedEquiv` gives equality over \(F\).
