# Induced torus cocycles over the adele ring

The quotient by the central induced torus in Arthur, *A stable trace
formula II. Global descent formulas*, §1, pp. 11–13, calls for a comparison
of restricted products. `AdelicInduced.isTrivial` supplies a cohomological
ingredient for lifting adelic points. For an induced torus over a number
field, base changed to its adele ring, every cocycle on an affine faithfully
flat cover is trivial on that cover.

`patch` uses `Global.exists_adele_idempotent_patch` independently in each
factor of a product of adele rings. Given a finite sum equal to one, this
selects a unit by orthogonal idempotents. `pic_of_patch` adapts the
invertible module argument for geometric adeles in
`Langlands.Stabilization.Elliptic.LocallyFromAdelicLocusProof`. For an
invertible module, write one as a finite sum of evaluations of dual vectors
on vectors. Patch both lists using the same idempotents. Orthogonality and
idempotence give a single evaluation which is a unit, hence a surjective
functional. This functional is an isomorphism, so the Picard group is
trivial.

By `tensorEquiv`, tensoring the adele ring with a finite product of number
field extensions gives a product of their adele rings. This uses the finite
product tensor equivalence and `Global.numberFieldAdeleTensorEquiv`.
Consequently `pic_tensor` applies to the coefficient algebra in a Weil
restriction presentation of the induced torus after base change. The
Picard triviality criterion for Weil restrictions of the multiplicative
group finishes the proof.
