# Recovering the selected spectrum from compact height cutoffs

`CutSpectrum.Statement` connects the factored series of MW X.7.3 to the
spectral labels of X.7.2, in the normalization of `AdelicDiscreteModel`
and `LeviPeak.Cut`. See Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, X.7.2–X.7.3, pp. 1228–1233.

Consider countably many continuous integrable functions \(g_i\) on the
real frequency space, including the spectral coefficients in these terms.
Suppose their \(L^1\) norms are summable and they have a summable family
of uniform bounds. Assign each term its pair \(\ell(i)\) of infinitesimal
and outside Hecke characters. `selected` groups them into
\[
   t_j(p)=\sum_{\ell(i)=j} g_i(p).
\]
Let \(h\) be an almost compact test with smooth compact cutoffs \(b_X\)
equal to one at \(X\). The spectral input concerns compact tests only.
For each \(j,X\) the selected normalized trace on the compact test
\(b_X(H)h\) must be
\[
     p\longmapsto \int t_j(u)\widehat b_X(p-u)\,du .
\]
Here the forward Fourier transform uses the negative phase with \(2\pi\).
This hypothesis records the effect of the height cutoff on the proposed
spectral expansion.

The \(t_j\) are continuous and integrable with summable \(L^1\) norms.
Their inverse transforms give exactly the normalized height coefficients
of \(h\). At every height, summing the individual inverse transforms
within a label and summing over the labels both converge to the prescribed
values.

If each inverse transform of \(g_i\) is integrable and these \(L^1\) norms
are summable within each label, the height coefficients are integrable.
Then `LeviPeak.frequency` equals \(t_j\) everywhere and `LeviPeak.Absolute`
holds. Summation over labels recovers both the original pointwise series
and the series of integrals. No bound uniform in the label is required
for the inverse-transform norms.
