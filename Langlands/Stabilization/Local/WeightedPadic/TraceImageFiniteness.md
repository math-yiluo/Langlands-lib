# From primitive pairs to the visible elliptic quotient

`TraceImage.EllipticReductionStatement` asserts the implication from
[`Generation.PrimitiveFiniteness`](InductionGenerationInputs.md) to
[`TraceImage.EllipticFinitenessStatement`](TraceImageDescent.md), in the
same arbitrary universe of representation spaces. Both propositions concern
rational twisted sources over nonarchimedean local fields of characteristic
zero with admissible character and full lattice coordinates for the height.

This is an internal reduction suggested by the definitions of `Primitive`
and `proper`. An ordinary irreducible pair outside the primitive set comes
with a presentation as an entire induction from smaller Lie dimension,
up to a scalar on the operator at the origin. Its trace should therefore
belong to `proper`. Among primitive pairs meeting the level, the hypothesis
gives finitely many twist classes. The conclusion asks for finitely many
families spanning the visible traces modulo `proper` and also a normalized
finite linear combination of phases supported on heights of common central
periods. The second requirement motivates choosing representatives by
unitary twists cancelling the central characters on lifts of a sublattice
of finite index. No such choice is assumed in the hypothesis.
