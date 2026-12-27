# The adelic Levi series with a finite-place epsilon factor

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, X.7.2, p. 1228, define a sum of products on the Levi, each
containing a single local epsilon factor. `EpsilonSeries.Statement` gives
a sufficient condition for absolute convergence and inversion for one
such summand with a distinguished finite place. It combines the reduction
in X.7.3, pp. 1232–1233, (8), with an integrable lift of the class from
VIII.4.4 and the derivative criterion for the series of X.7.2 (3).

## From families of twists to finitely many traces

For a local twisted chart, fix the split component $A$, descent laws and
a family $E$ of admissible unitary representations with descending twisted
traces. For each compact open $K$, `Separation` assumes the existence of
a family $\Omega$ whose imaginary twists distinguish the zero orbital
class on compact $K$-biinvariant tests. Before twisting, the family must
satisfy `EpsilonBound.Reduction` with $E$ and a finite set of characters
of $A(F)$. This requires reduction up to phase and proper induction to a
representative with the same central character and finiteness at fixed
character and level. The family and characters may depend on $K$.
Separation on compact classes is an additional input beyond the estimate
on globally occurring representations in (8).

The first assertion deduces `EpsilonLift.Detects`. On one height the
twist changes a trace only by a scalar. The common central character
permits reduction on the full span of translates of compact cuspidal tests.

## The finite-place summand

Take an adelic twisted proper Levi, its discrete model with counted
spectra for the main and proper terms, and a compatible chart `AtLevi`
at $p$. Assume `FinitePlaceHeight.Spans`, `EpsilonLift.FiniteHeights`
and `Separation` there. Require cuspidality and rapid decrease of the
height coefficients for the traces of $E$ on the actual class
$q=\epsilon_{\tilde M,p}(f_p)$. Assume the local lifting, height,
compact decomposition and spectral results listed in `Statement`.

There exists one Haar integrable almost compact representative $g$ of
$q$. For every compact adelic test $v$ there is a system of smooth
height cuts on the function with value $g(x)v(z)$ at the product of
$x$ at $p$ and $z$ away from $p$. At levels containing $p$ the cuts
inherit the unit condition outside the level from $v$. For any level,
the normalized height functions are continuous and integrable, and their
Fourier transforms are integrable with summable integrals of the norms.
Inversion holds at every height and gives a summable majorant independent
of height. The statement concerns the distinguished finite-place factor.
It leaves the other factors to be supplied through $v$.
