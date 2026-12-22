# Specialization of a graded maximal reflection

`MainDiagram.maximalRegularity` proves `MaximalRegularityStatement` for
the two inducing actions related by a lift and its literal inverse. This
is the regularity argument used in AGIKMS, Theorem 6.5.1, Step 4, with
the normalization of §1.7 and the same-Levi comparison of §A.6.

## The two Weyl integrals

Apply `reflectionChambers` first with the original line and then with the
translated line and reversed parameter. The translated slope is the old
slope composed with the inverse Levi isomorphism. In each case `compared`
uses the specified Arthur entry on the same-Levi quotient to obtain equality
with its normalized left translate near zero, off zero. Increasing the
chamber bound preserves the integral identity, and the parameters $s$ and
$-s$ both range over the whole plane. Thus one positive bound $c$ works
for both chambers. The two integrals have cleared coefficients at this
stage, with no choice of a limiting value required.

## Inversion and adjunction off zero

Write the representative as a product with the identity to apply the
product-lift lemmas. `correction_product` makes the two left scalars
multiply to one at zero, including the unit on the reverse side.
`left_laws` uses the opposite blocks to supply the scalar identities in
`reflectionInverseOn`. The remaining inputs are the two chamber comparisons
and the product, diagonal and conjugation laws in `ArthurRelations`.
The resulting two inverse identities hold on a punctured neighborhood.

For adjunction the map $s\mapsto-\bar s$ sends $\Re s>c$ into
$\Re(-s)>c$. Compose the reverse integral with the identification of the
twice-translated action. This does not change evaluated section values,
and the scalar moves through the identification by linearity.
`Series.clearedCoefficients` gives meromorphy and simultaneous analyticity
on the punctured imaginary axis for the compact coefficients in both
directions. `literalScalars` supplies the adjoint normalizations with
extra multiplier one. The integral form `reflectionAdjointOfIntegrals`
now gives the pairing identity along that axis.

## At the unitary parameter

`reflectionSpecialization` applies to the two chamber integrals and these
punctured identities. It specializes both families in compact charts and
gives inverse bijections, adjunction, and preservation of the compact
pairing at zero. Forgetting equality with the initial families away from
zero gives the two `RegularIntegral` conclusions.
