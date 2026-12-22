# The subspace of coefficients with meromorphic moments

For a determinant shift $\delta$ and its coefficient space $E$, let $B$
denote `momentTarget`, the submodule of evaluations at $\nu+\delta$ admitting
a regular extension from $U_0$ to $U_j$ after multiplication by one entire
function that is not identically zero. `momentMap` is the complex linear map
$e\mapsto b_e$ of `ArchimedeanIntegralEvaluation`, and `meromorphicCoeffs`
is the inverse image $S$ of $B$ under this map.

`evalDerivative` precomposes with infinitesimal translation on the input.
It commutes with multiplication by any scalar family. Consequently its
preservation of regular extensions, proved in `ArchimedeanRegularEvaluation`
for holomorphic input parameters, passes to the saturation by entire
denominators. This proves `evalDerivative_mem`.

The identities of `ArchimedeanMomentDerivative` then show that $S$ is
stable under infinitesimal translations by the split part and nilradical of
the target parabolic. The scalar multiplier in the split identity is affine
in $\nu$. With the hypotheses of `extendible_integralMoment_of_constant`,
the space $S$ also contains all coefficients constant on $N_Qw$.

Finally `moment_split_mod` and `moment_nil_mod` express the induced
relations modulo $B$. If $d(H)e-ce$ belongs to $S$, precomposition of
$b_e$ by the split derivative at $H$ is congruent to
$(w\nu(H)+\rho_Q(H)-c)b_e$. If $d(N)e$ belongs to $S$, precomposition
by the nilradical derivative at $N$ gives an element of $B$.
