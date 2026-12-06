# Finite-place spherical block-swap factors

At a finite place \(v\) of a number field, take additive Haar measure
on \(F_v\) with \(\mathcal O_v\) of volume one. Its rectangular product
has the integral matrices of volume one, so uniqueness of additive Haar
identifies it with `localBlockSwapMeasure`.

Let \(\alpha\) be the Satake tuple of the first factor and \(\beta\) the
Satake tuple of the dual of the second factor. The unramified normalized
Borel spherical section defining `localBlockSwapSphericalSection`
has parameters \(\alpha_i q_v^{-s}\) on the first block and
\(\beta_j^{-1}\) on the second. Its rectangular kernel is invariant
under entrywise integral translations and absolutely integrable if
\(\lvert\alpha_i\beta_j q_v^{-s}\rvert < 1\) for each pair.
`integral_localBlockSwapSphericalSection` gives the integral as
\[
\frac{L_v(s,\alpha\times\beta)}{L_v(s+1,\alpha\times\beta)}.
\]
The proof applies the rectangular spherical integral formula and then
evaluates the two pair Euler polynomials at \(q_v^{-s}\) and
\(q_v^{-(s+1)}\).

This is the unramified scalar in Mœglin–Waldspurger,
*Le spectre résiduel de GL(n)*, §I.1, pp. 606–607, specialized to a
single swap of two blocks.
