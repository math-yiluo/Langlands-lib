# A power map into the identity component

Let \(G\) be a smooth affine group scheme over a field \(k\), and write
\(j:G^\circ\to G\) for its identity component. `IdentityComponent.PowerLift G`
records a positive integer \(e\) and a morphism of \(k\)-schemes
\(p:G\to G^\circ\) satisfying \(j p(x)=x^e\).

`exists_powerLift` applies the finite component argument of
`QuasiCompactComponentPowers` over an algebraic closure to the base change
of the open subgroup \(j\). This gives one exponent for which the power map
lands in the subgroup on geometric points. Smoothness over the field gives
reducedness of the source. The closed immersion factorization criterion in
`SplitExistence.ExtPoints` therefore supplies \(p\) over \(k\).

`PowerLift.lift_point` evaluates the resulting identity on any test scheme.
In particular the same exponent applies to points with values in a ring
with idempotents, as needed for adelic centralizers. Cancelling the inclusion
gives `inclusion_lift`, the identity \(p j(y)=y^e\) on \(G^\circ\). If \(G\)
is commutative, raising to this power preserves products on every test
scheme. Cancellation then proves multiplicativity of the lift and
`PowerLift.hom` bundles it as a group scheme homomorphism.
