# The real Harish-Chandra pair on a small Harris presentation

An algebra equivalence intertwining involutions restricts to an isomorphism
of the similitude Lie algebras. The defining equation that the sum of an
element and its involution is scalar is preserved in both directions. The
commutator is preserved by the same algebra map. Applying this construction
to the real tensor algebra and extending scalars to the complex numbers gives
`realLieEquiv` and `complexLieEquiv`. The Lie equivalences intertwine the
adjoint actions by multiplicativity in the algebra coordinates, with the
complex identity following on pure tensors.

The formula in `SimilitudeStabilizerChart` expresses the Kottwitz homomorphism
in the local Harris charts. Corresponding places have the same signature, so
the real tensor equivalence identifies these homomorphisms. Their actual real
group centralizers correspond by the commutation equation. The restriction of
the point homeomorphism is `archimedeanCentralizerHomeomorph`.

At corresponding real places the matrix exponential is computed by the same
series. The point map also preserves the scalar in the defining Lie algebra
equation, hence it preserves the exponential's multiplier. The tangent
relation transports along the centralizer homeomorphism by precomposing each
linear functional with the real algebra equivalence.
