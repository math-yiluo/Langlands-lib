# The smooth extension of the invariant integral from its inputs

Module `Langlands.Representation.RealReductive.InvariantIntegralExtensionReductionProof`.

## Main result

`invariantIntegralExtensionReduction : InvariantIntegralExtensionReductionStatement`: when the
orbital integrals of higher split rank vanish, the invariant integral extends smoothly across
all walls (`InvariantIntegralExtensionStatement`, Wallach 1988, 7.4.10, printed pp. 249–250;
Bouaziz 1994, 3.3.1). The inputs are those of `InvariantIntegralRegularityReductionStatement`
(the integrability of the regular orbital weight, the regularity of the invariant integral on
compact Cartan subgroups and its parametric form, the continuity of the constant term and the
Levi reduction) together with the jump relation across the walls of the real roots
(`InvariantIntegralJumpRelationStatement`).

## Proof

`invariantIntegralRegularityReduction` gives `InvariantIntegralRegularityStatement` from the
first five inputs, and `RealReductiveGroup.invariantIntegralExtension_of_regularity_of_jumpRelation`
gives `InvariantIntegralExtensionStatement` from it and the jump relation.
