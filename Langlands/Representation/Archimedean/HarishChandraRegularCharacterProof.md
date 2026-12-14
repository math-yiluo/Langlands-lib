# Harish-Chandra's regularity theorem for unitary characters

`Langlands.Archimedean.harishChandraRegularCharacter` proves
`Langlands.Archimedean.HarishChandraRegularCharacterStatement`.
The proof uses the vector space case from `HarishChandraVectorCharacter`
by changing the atlas on the same group. The manifold model, the model
vector space, the group and the representation space retain their independent
universes.

## Changing the atlas

For a boundaryless model \(I\) on \(E\), the extended charts form an atlas
with values in \(E\). `BoundarylessVectorCharts` equips the group with the
corresponding Lie group structure. Its tangent conjugation operators and
its Lie bracket agree on \(E\) with the original ones.

The radical and the complex innerness condition depend on the Lie algebra
structure. To transport them, `modelAdjointConditions` expresses them using
a bracket on the fixed vector space, proofs of its Lie algebra laws, and
the family of adjoint operators. Substituting equal brackets and operators
preserves these conditions by proof irrelevance. The other class hypotheses
depend only on the underlying topological group. This proves
`isHarishChandraClass_boundarylessVectorCharts`.

For every element, equality of the tangent conjugation operators gives
equality of the dimensions of their generalized eigenspaces for eigenvalue
one. Thus the points minimizing this dimension form the same regular set
in both atlases.

## Returning the character to the original model

Apply `exists_regularCharacterFunction_vector` to the new atlas, with
the original Haar measure, compact subgroup and representation. The
maximality assumption in the statement is unnecessary for this step.
The same function is continuous on the original regular set, and central
covariance involves only the group and representation.

For any smooth compactly supported test in the original model,
`contMDiff_boundarylessVectorCharts` supplies smoothness of its underlying
function in the vector atlas. Its support is unchanged. The two integrated
actions agree definitionally because the integrand uses that same function.
The integrability, trace-class property and trace identity therefore follow
from the vector model for every original test. This is the content of
`isRegularCharacterFunction_of_vectorCharts`.
