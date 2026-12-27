# Compact pieces of an almost compact Levi test

`LeviSeries.Statement` gives a sufficient criterion for the absolute
convergence needed in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, X.7.2, pp. 1228 and 1230, (3), and X.7.3,
p. 1231, proposition. It uses the normalized height coefficient of
X.5.1, p. 1206. The decomposition below is a way to reduce the
estimate to compact tests.

Assume `HeightFibre.Statement`, `CompactSpectrum.Statement` and the
counts on the untwisted quotient and the proper induction sources.
Fix an almost compact test presented by `LeviPeak.Cut`. Suppose its
underlying function is a pointwise sum of compact adelic tests \(v_n\).
Each \(v_n\) vanishes outside the inverse image under the height map
of a measurable set \(s_n\). Their volumes have a common finite bound,
and each height belongs to only finitely many \(s_n\).

Let \(j\) range over pairs consisting of an infinitesimal character
and an outside Hecke character. Write \(t_{jn}(p)\) for `L.value` on
\(v_n\) at this pair. The remaining hypothesis is
\[
  \sum_{(j,n)} \int |t_{jn}(p)|\,dp <\infty .
\]
It requires summability across the pieces as well as the labels.
An estimate for each compact piece separately would not suffice.

Then the height function for each \(j\) is continuous and integrable.
At every height it is the sum of the height coefficients of the
pieces. At every frequency its Fourier transform is the sum of the
\(t_{jn}\) over \(n\). The transforms are integrable and the integrals
of their norms are summable over \(j\), as required by `LeviPeak.Absolute`.
