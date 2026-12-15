# The root basis of the Vogan nilradical

For the theta-stable parabolic attached to Vogan character data, `nilRoots`
is the finite set of roots on which the grading is positive. The nilradical
is the sum of their root spaces by `thetaParabolic_hasRootGeometry`.

`exists_nilBasis` chooses a nonzero vector in each such space. The restriction
of complex Cartan weights to the real Cartan is injective, so independence
follows from `iSupIndep_cartanRootSpace`. The root spaces are one-dimensional,
which gives spanning. The resulting basis belongs to the nilradical viewed
as a subspace of the ambient complexified Lie algebra.

`nil_halfSum` evaluates a half-sum supported on these roots as a finite sum.
In particular `rhoParabolic_apply` evaluates the half-sum for the nilradical.
`trace_nilradical` computes the trace of the adjoint action of any complex
Cartan element on this subspace. Its matrix in the chosen basis has the root
evaluations on the diagonal, so the trace equals twice the parabolic half-sum
evaluated on that element. This formula is used to study the differential of
the inducing character in `HasThetaStableData`.
