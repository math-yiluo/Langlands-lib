# Fields and stabilizers at the puncture

In the local twisting construction of Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §3.3 and §4.15.1, the chosen regular pair gives the
reference field on the puncture. This module derives the corresponding
point identities in the description by equivariant maps of torsors.

Consider a span from the puncture to the open and the disc, all over one
base. A pair modification has a direct realization if it is identified
with the restriction of a global quotient object with a given open frame.
For any point of the open reference torsor over the puncture,
`DiscFrames.realized_field` computes the field after transporting the
puncture point to the realization. The proof uses naturality of
`pairPoint`, the formula for the direct restriction and compatibility of
the open frame with the field. `DiscFrames.pairPoint_field` gives the
same field on the original disc torsor by compatibility of the comparison.

For a pair $P$ in a fixed Hitchin fibre, `HiggsFiber.referencePoint`
changes the base of the open point along the span to view it over the
curve family from the disc. `realized_liftField` equates its field to that
of the transported point. In `realized_action` take a centralizer element
and a structure group element on any disc test mapping to the puncture.
Suppose the latter, viewed over the curve family, equals the stabilizer
evaluation of the inverse centralizer element at the reference point
pulled to this test. Then the auxiliary action of the centralizer on the
transported point equals ordinary multiplication by that structure group
element. This follows by naturality of pullback on points and
`action_eq_of_liftField`. No transitivity or regularity hypothesis is
needed for this implication.
