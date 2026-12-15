# The full Levi representation attached to a connected representation and a sign

Let $M$ be the norm-one Levi of a parabolic pair whose split part equals
the split part of the Cartan before the inverse Cayley transform. Assume
that the transformed Cartan is compact. Write $H=M^\circ$, $C$ for the
central coroot sign and $U=H\langle C\rangle$. The representation
`wallLeviRepresentation` on $M$ extends a Hilbert representation $\sigma$
of $H$ by letting $C$ act by a prescribed scalar $a$ with $a^2=1$, then
induces from $U$ to $M$. This requires $\sigma(C)=aI$ if $C\in H$.
`wallLeviRepresentation_model` supplies the action on $U$ and the
intertwining isometry onto the full quotient model used in
`inducedCharacter_eq_adjacent_of_induced`.

Assume $\sigma$ is irreducible and satisfies `IsDiscreteSeries` for the
component measure associated to a Haar measure on the norm-one slice of
$M$. Suppose that for each $g\notin U$ the only bounded intertwiner from
$\sigma$ to $h\mapsto\sigma(ghg^{-1})$ is zero. Then
`isBasicData_wallLeviRepresentation` proves that the resulting representation
is an irreducible discrete series of $M$ and gives basic data at exponent
zero. The sign and disjointness conditions are hypotheses.

## Derivation

The coefficient calculation works for an open subgroup $H$ in a group $G$
with a right invariant measure. Let $F$ be a matrix coefficient on $H$
extended by zero. The corresponding coefficient of `involutionOperator`
is $F(g)+1_{G\setminus H}(g)a F(gc)$. The indicator handles the case
$c\in H$ as well. Pullback of measure along the open inclusion and right
translation invariance give square integrability. Restriction to $U$ and
`memLp_coefficient_of_finiteIndexInducedEmbedding` give square integrability
after induction for a measure invariant on both sides.

For a real reductive group equal to its norm-one subgroup with zero split
Lie algebra, the identity component also equals its norm-one subgroup, by
`finrank_identityComponent_lieSplitComponent` and connectedness. Thus
`discreteSeriesHilbertCoefficients` gives unitarity and square integrability
for all connected Hilbert coefficients. Transport Haar measure from the
full slice, use the calculation above, and pull the coefficients back to
the slice. The disjointness criterion of `CentralInvolutionInduction` gives
irreducibility, and `isAdmissible_of_isIrreducible_isUnitary` gives
admissibility. For the Levi, the compact Cartan gives the vanishing of the
split Lie algebra, and `isCartanSubalgebra_zeroLevi_compactPart` supplies
the Cartan required for cuspidality.
