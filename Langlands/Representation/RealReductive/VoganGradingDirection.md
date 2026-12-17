# Grading estimates along real compact directions

`HasSmallKernel x p` asks for an element $H$ in the negative eigenspace of
the Cartan involution which commutes with $x$. In the anti-fixed centralizer
of $H$, the $r$-eigenspace of $\operatorname{ad}(x)$ must lie in a space of
dimension at most one if $|r|=p$, and must vanish for other nonzero real
$r$. The condition is preserved by negation of $x$, and `multiplicity`
applies `adMultiplicity_le_of_kernel` to each positive degree.

For a compact type satisfying `MeetsGradingBound` with finite index types
in universe zero, take a real compact $X$ in the derived algebra. If
$x=iX$ satisfies `HasSmallKernel x p` with $p\ge0$, then `abs_eigen_re_le`
bounds the absolute value of the real part of every eigenvalue of $x$ on
the type by $p/2$.

The proof chooses a compact Cartan containing $X$ and extends its adjoint
weight basis to the full algebra. The adjoint eigenvalues at $iX$ are real
by self-adjointness and positivity of the trace pairing with the dagger.
Base change preserves derived membership. The grading bound therefore
applies, and `IsRealAdBasis.half_sub_le` controls its right hand side.
Repeating this for $-X$ gives the lower bound. This is an internal
consequence of the compact type estimate and the multiplicity comparison.
