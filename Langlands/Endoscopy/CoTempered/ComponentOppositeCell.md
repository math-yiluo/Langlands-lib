# The identity representative in opposite induction

This internal specialization of `geometricTerms_of_cells` treats the
induction direction from an opposite chart to a standard chart for the
component comparison of AGIKMS Appendix B. The hypothesis on the longest
entry is that the geometric representative in the group is the identity.
The label in the folded Coxeter system remains the longest representative.

`InductionChart.sourceCoefficient` pulls the restricted Levi representation
twisted by the chart character back along the chart projection. Its
smoothness follows from openness of the character kernel and continuity
of the projection. The source operator is the given action of the outside
element. The chart projection intertwines the two conjugations, the
character is invariant, and conjugation is involutive. These facts give
`source_action`. At the identity representative the equation for the
left translation forces that translation to be one. Thus `source_identity`
identifies the corrected operator with the original outside action.

`geometricTerms_of_opposite` assumes the stable cell cover with the
specified longest data, exact terminal data, the chart splitting on the
target, and the indicated closedness and compact subgroup hypotheses.
It uses Haar measures on the ambient and Levi identity subgroups.
As in `geometricTerms_of_cells`, the Levi measure must be right invariant
and agree with the restriction of the full Levi Haar measure.

It uses chart identifications of the original induction and of the target
induction with its assigned source. The input identification gives the
formula on values because the inverse conjugation is the same involution.
The preceding identities supply the source coefficient and action
conditions in `geometricTerms_of_cells`. In particular the longest
operator requires no independent sign choice. This assertion concerns
the value action before the orientation and Euler signs are inserted.
