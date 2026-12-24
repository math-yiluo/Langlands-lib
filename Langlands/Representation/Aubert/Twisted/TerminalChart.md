# Outside action in coordinates on the terminal quotient

`General.Complex.FamilyChart.terminal_component` compares the component maps
on two parabolic families in the same ordered root coordinates. The group
chart must intertwine their automorphisms and the two permutations of the
roots must agree. The input transports may go between different smooth
representations, provided they have the same underlying linear map in the
two charts. The terminal isomorphism intertwines the resulting signed
transports at every degree.

The proof evaluates a section at a point in the second chart. Pulling back
the point by the inverse automorphism commutes with the chart. On a Jacquet
class represented by a vector, both composites therefore give the class of
the same transported vector. In each degree the inverse permutations pick
out the same cut and the orientation signs agree. The calculation passes
to the quotient by the incoming boundary by surjectivity of the projection.

`Twisted.IndexTwo.TerminalData.chartIso` composes the restriction
isomorphism for the signed extension with this change of charts.
`chartIso_component` identifies the action of the distinguished outside
involution under that isomorphism with the signed transport in the new
coordinates, using `full_epsilon` on the source. This is an internal
change of coordinates for the signed complex motivated by AGIKMS,
Appendix B, §§B.4–B.5. It uses no concentration or irreducibility hypothesis.
