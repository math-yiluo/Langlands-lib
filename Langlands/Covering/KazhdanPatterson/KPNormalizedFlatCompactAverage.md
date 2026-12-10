# Right compact averaging of normalized flat sections

Let \(B\) be a compact subgroup of the adelic cover projecting into the standard compact subgroup. For a finite Borel measure \(m\) on \(B\) and a continuous weight \(a\), form the right kernel average
\[
  A f(g)=\int_B a(k) f(gk)\,dm(k).
\]
`flatBorelFamily_coverRightCompactKernelAverage` commutes this average with the flat height twist. Right multiplication by an element of \(B\) preserves the Iwasawa diagonal norms. The height factor is therefore constant in the averaging variable and can be taken out of the integral.

`coverRightCompactKernelAverage_mem_kpEisensteinSections` preserves the smooth Eisenstein section space. The proof transports smoothness to the group-scheme cover, applies smoothness of right compact kernel averaging, and transports the result back to the matrix presentation. Averaging the left transformation laws preserves the inducing character, unipotent invariance, and rational diagonal invariance.

`IsKPNormalizedIntertwiningFamily.flatValue_coverRightCompactKernelAverage` uses the covolume-one measure, an Eisenstein character with its real exponent, and reciprocal ordered root-power Hecke characters with completed L-functions. It assumes that the input and its average are sections and that the untwisted normalized values of the input are sections in a fixed target inducing space on the source strip. It proves
\[
  N_w(F_{Af}(\nu))=A\bigl(N_w(F_f(\nu))\bigr)
\]
throughout that strip, where \(F_f\) is the flat family through \(f\).

On the regular part of the inversion-root convergence region in the strip, both normalized values are the same scalar factor times their coordinate integrals. The product integrand is bounded by the spherical majorant in the inversion coordinates times a constant. Right compact invariance makes this bound uniform in \(k\), so Fubini gives the equality on this open region.

On every compact subset of the strip, continuity of the identity enveloping coordinate on the compact orbit \(gB\), followed by restoration of the flat height, bounds the weighted normalized integrand uniformly. Holomorphy under the finite measure integral then gives holomorphy of the averaged value. Regularity is open and dense, and the dominant chamber supplies a point in the intersection of the strip and the convergence region. The identity theorem on the convex strip gives the desired equality at all strip parameters.
