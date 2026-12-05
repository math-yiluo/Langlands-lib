# Reduction of Harris finiteness to the matrix pair

`HarrisMatrixLieFiniteCover` asks for a finite family of complex Lie algebra
representations for each scalar function on the centre of the matrix
enveloping algebra. Every irreducible Lie representation with that scalar
action and a compatible admissible action of the Harris matrix stabilizer
must be Lie-isomorphic to a member of the family. Compatibility includes
local finiteness, continuity of coefficients, differentiation along the
matrix pair's tangent curves, and covariance with respect to the adjoint
action.

`KottwitzReal.harrisGKFiniteness_of_matrixLieFiniteCover` deduces
`KottwitzReal.HarrisGKFinitenessStatement` from this cover. The chart pulls
the group and Lie algebra actions back by the inverse equivalences.
Surjectivity of the group equivalence identifies the orbit spans.
Continuity in both directions preserves the coefficient conditions and
identifies the intertwiner spaces that enter admissibility. The inverse
charts carry matrix tangent curves to actual tangent curves, and the Lie
chart intertwines the adjoint actions. On the enveloping algebras the two
actions agree after transport because they agree on every Lie generator.
Restricting the enveloping equivalence to the centres transports the scalar
function.

The actual Harris stabilizer has tangent one-parameter subgroups through
every element. Lie-stable subspaces are therefore group-stable, so joint
irreducibility implies Lie irreducibility. For every cover index reached by
an actual module, the proof chooses an actual representative. It composes
the two Lie isomorphisms through the common cover entry and uses the
one-parameter subgroups again to obtain an intertwiner of the group
actions.

The reduction uses the real matrix chart of the Harris pair attached to
Kottwitz's centralizer in *On the λ-adic representations associated to
some simple Shimura varieties* (1992), §1, p. 654. The finiteness statement
being reduced is the Harris-pair case of Harish-Chandra finiteness in
Wallach, *Real Reductive Groups I* (1988), Theorem 5.5.6.
