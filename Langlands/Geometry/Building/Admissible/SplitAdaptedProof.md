# Adapted pairs for split groups

`Langlands.Geometry.Building.splitAdapted` proves `SplitAdaptedStatement` in
universe `u`. It gives adaptedness under the special-point and stabilizer
hypotheses and proves that adapted pairs exist.

`IntegerValuationBuildingData.isAdaptedChart_of_nested_stabilizers` first
conjugates the homomorphism in the source and target charts. In the base
charts, `normalizer_displacement_of_nested_stabilizers` gives a simultaneous
translation vector at the two chart origins. The affine normalizer action
extends the comparison to all translates, which proves conditions (1) and
(2) of Definition 14.5.1.

For condition (3), the quotient relation expresses a reduced point fixer as
a product of a sharp fixer element and a normalizer element fixing the
apartment point. The sharp fixer lies in the character-valuation kernel. For
an enlarged point fixer this places the normalizer element in the same
kernel, so it fixes the enlarged chart point and condition (2) applies.
The filtration transport of `SplitAdaptedFiltration` gives the inclusion for
the sharp fixer by generation from the translated depth-zero root groups.
The two factors then give the full stabilizer inclusion.

`stabilizerTorus` proves Lemma 14.8.1 and supplies a compatible target chart
for each source chart. `KPApartmentData.isSpecialBuildingPoint_apartmentMap_iff`
reflects specialness in the source chart. For existence, `SplitAdaptedFixedPoint`
gives a special source point and a target fixed point for its stabilizer image.
The central split component factors through the source chart torus and is fixed
by conjugation. Composing with the torus map from `stabilizerTorus` places the
fixed point in the required enlarged torus locus.

Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
Lemma 14.8.2 appears on printed pp. 506–507 (PDF pp. 537–538). The enlarged
apartments and stabilizers use Remark 14.5.2 on printed p. 500 (PDF p. 531).
