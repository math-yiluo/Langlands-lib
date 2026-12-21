# Changing group coordinates in the signed terminal quotient

`Complex.ParabolicFamily` records the input to the normalized complex in
removed-root order. A `Complex.FamilyChart` from a family on $G$ to one on
$H$ uses a topological group isomorphism $e:H\to G$ identifying all three
families of subgroups at each index. This change of coordinates uses the same
ordered set of roots throughout. It is useful for comparing the complex of
AGIKMS, Appendix B, §§B.2 and B.4, in a rational chart with the complex for
a concrete open subgroup.

`FamilyChart.termIso` composes the change of group for normalized induction
with the one for normalized Jacquet restriction. At $x\in H$ it evaluates an
induced function at $e(x)$ and transports its coinvariant value. To check
compatibility with a transition, `diagramEquiv` writes that value as the
class of a vector. Both composites give the class of the same vector for
the larger radical. Hence the diagram isomorphism commutes with the signed
differential, since it preserves the indices and the exterior insertion signs.

`map_boundary` uses surjectivity in the preceding degree for one inclusion
and commutation with the differential for the other. In degree zero it uses
the zero boundary. The resulting quotient equivalence is equivariant by
`degree_action`. Naturality of each term isomorphism implies `degree_natural`,
which descends through the surjective terminal projection to give `terminalIso`
at every degree. The argument requires no vanishing theorem.
