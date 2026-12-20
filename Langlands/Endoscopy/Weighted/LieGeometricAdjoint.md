# The adjoint action modulo the geometric centre

`GeometricLie.adjointQuotient` gives a representation on the geometric
Lie algebra of an affine group scheme $M$ over $F$, with connected
reductive base change to the algebraically closed field $K$. Its domain
is $M(K)/Z(M(K))$. `adjointQuotient_mk` recovers the usual adjoint action
on every lift. This is the centre quotient used to interpret adjoint
torus conjugation in matching coordinates.

The key point in `center_smul` is to pass from the abstract centre on
geometric points to the scheme centre. On the base change to $K$, the
coordinate ring is a finitely generated domain. The Nullstellensatz in
`BorelFieldExtension.exists_algHom_ne_zero` supplies a point separating
each nonzero function from zero. The separation criterion
`RationalCenterComparisonProof.center_le_schemeCenterPoints` therefore
applies. We transport the point by the coefficient and base change
equivalences and restrict the scheme centre to the coefficient test.
`Lie.adjoint_eq_self_of_mem_scheme_center` gives triviality on the
base changed Lie algebra, and `Lie.kernelBaseChangeLinearEquiv_adjoint`
transports that equality to the original geometric Lie kernel. The
quotient universal property now factors the adjoint representation.
