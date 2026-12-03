# The distinguished Casimir comparison for the Harris pair

`harrisDistinguishedCasimir` proves `HarrisDistinguishedCasimirStatement`.
The inclusion of the distinguished matrix factor lifts the trace-normalized
Casimir tensor to the full Harris Lie algebra. The adjoint action of the Lie
algebra on this factor is the bracket with the traceless distinguished
component. The group adjoint action on this factor is matrix conjugation.
The Casimir tensor is symmetric and invariant for both actions by the
trace-form identities in `SpecialLinearCasimir`.

The Casimir on the Harris module commutes with the Lie action by
infinitesimal invariance of the tensor. It commutes with `K_∞` by group
invariance and covariance of the Lie representation. Subtract the scalar
Casimir action on the coefficient `W`. The resulting endomorphism is zero
or bijective by irreducibility. In the bijective case, its tensor with the
identity on `W` is the bijective Casimir difference. The group-equivariant
Wigner contraction then vanishes on the cohomology. A nonzero class forces
the zero alternative, giving the scalar comparison from Borel–Wallach,
Theorem I.5.3(ii).
