# Nonvanishing of the integral on the diagonal Cartan

Let $P$ satisfy `Kernel.IsKernel`, write $D(p,s)=\operatorname{diag}(p,s)$, and
use the self-dual product measure on $F^2$. `integrable_phase_J` proves the
absolute integrability of $\psi(ap+bs)J(D(p,s),f)$ by integrating `phiFun` first
over the compact factor and then over the upper triangular entry. Its agreement
with the phased orbital integral almost everywhere, up to the Iwasawa constant,
follows from [the formula for orbital integrals](SplitMatrixFormula.md). Taking
$a=b=0$ gives `integrable_J`.

`J_ne_zero` uses the zero extension of $J$ and the definition of the orbital
integral. If it is nonzero, the point is regular and some conjugate meets the
nonzero locus of $f$. For a nonnegative real-valued test, `J_ofReal_norm` gives
$J=\lVert J\rVert$ as a complex number, by integrating the real norm of the
orbit function and using nonnegativity of the half-discriminant.

For the trace pairing, suppose the only regular orbits contributing to the test
have split centralizer and that $\int f\,dX\ne0$ for the ambient self-dual
measure. If the unweighted diagonal integral of $J$ were zero, the norm identity
and absolute integrability would give $J(D(p,s),f)=0$ almost everywhere.
Apply `Kernel.WeylIntegration` with a normalization supplied by `IsKernel`.
[Reduction to the diagonal summand](SplitMatrixCartan.md) would force the
ambient integral to vanish since its weighted integrand also vanishes almost
everywhere. This contradiction proves `integral_J_ne_zero`.
