# The induced character calculation

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.3.6, p. 967, treat a character induced from a proper Levi by applying
VIII.3.5 and projecting its height coefficients. `Projection.InducedSpectrumStatement`
in `EndoscopicSpectrum` separates the calculation for one nonzero term
from the final finite linear combination. Both parts take the Fourier series
theorem as an explicit input.

In `ProjectionStatement` use $\Gamma$ for the lattice of $\tilde R$ and
$\Lambda$ for that of $\tilde M$. The linear map `p` takes the first into the
second. `q` represents the lower endoscopic compact theta value and `T` the
elliptic character of $\tilde R$. The compact classes `f x` are its slices at
projected height $x$, specified on every orbital row by `Slice`. For a Levi
$\tilde L$ with nonzero $d^{\tilde G}_{\tilde R}(\tilde M,\tilde L)$ take `b`
to be the projection to the height space of $\tilde L$. The geometric inputs
are injectivity of the pair of projections, finiteness of the projected support
in the form of a bounding finite set `K`, and `Rays`, requiring that nonzero
source coroot directions map to nonzero positive multiples of allowed target
coroots. The source directions used here may be limited to those needed for
the lower spectrum. These conditions are hypotheses on the projections.

Assuming the two spectral properties downstairs, the conclusion identifies
$T(f_x)$ with the sum over the fibre as in (3), proves rapid decay and a
coroot-rational extension, and gives the identity of Fourier series at the
pulled-back parameter. `InducedSumStatement` takes the coefficient identity
(2) as input with weights `d`, applies the individual estimates only where
the weight is nonzero and concludes the spectral properties and the last
sum formula on p. 967. For (2) one uses the descent of VIII.3.5 and the
constant term formula for the induced character. This statement does not
construct the induction of representations.
