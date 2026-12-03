# Compatibility of normalized CM witnesses on a common test

`levelDataBaseChange_eq_witness` compares two direct pullbacks along
equal base maps. It uses equality transport of the action object as the
rational isomorphism and multiplier one. Under the specified equality of
the transported representatives, this is a witness of the polarized
isogeny and level relation.

`pulledWitness_square_compatible` treats two maps to the same base and a
connected locally noetherian test with maps to their sources whose
composites agree. Start with two pointed representatives on the base,
with the positive object and numerical conditions on the first. Supply
witness isomorphisms between their restrictions to each source and the
indicated compatibility of the re-presented orbits.
The theorem shows that the pulled-back witness isomorphisms commute with
the canonical square comparisons on the common test. It assumes
geometric-point Hom faithfulness and geometric rigidity at the level in
use.

`isHarrisLevelWitness` is the predicate on a specified rational action
isomorphism asserting that some multiplier makes it a polarized isogeny
witness and that its level transport carries the source orbit to the target
orbit. Witnesses in this sense compose and invert.

The proof pulls the two witnesses back to the common test. The
composition comparisons are witnesses with multiplier one. The lemma
`levelDataBaseChange_eq_witness_of_transport` gives the equality comparison
as a witness between the two directly pulled representatives. It takes the
transport equality between the pointed representatives and uses the
induced equality of their underlying actions for the comparison isomorphism.
The positive object and numerical conditions of the first representative
persist under pullback, so connected-base uniqueness applies between the
two directly pulled representatives on the left. The lemma `witness_square`
uses this uniqueness to compare the two paths of witnesses and cancels
the direct-to-iterated comparisons to obtain the square equation.
