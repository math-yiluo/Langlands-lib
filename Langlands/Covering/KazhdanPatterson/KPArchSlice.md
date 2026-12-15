# Abel cancellation with the complementary variable fixed

Write $p,q$ for the projections of `KPArchPlaceFactors`. The kernel
`splitCorr` is the correlation of the product $\alpha(p g)\beta(q g)$.
For a smooth compact test $f$, `slice` fixes $q u$ and extends the resulting
function on the first factor to the full group as
$$g\longmapsto f(p g\, q u)\,b(q g).$$
This is a product test made with a right translation of $f$. It allows the use
of the original Haar measure without separate normalization of the factors.

For correlations $F_\alpha,F_\gamma$ with common second bump $\beta$,
`splitCorr_exchange` proves
$$ F_\alpha(p x\,q y) F_\gamma(p y\,q x) = F_\alpha(x)F_\gamma(y). $$
Exchange the second coordinates of the two integration variables by the
measure preserving involution of `KPArchPlaceSwap`. The product integrand
then rearranges by multiplicativity of both projections.

Apply the same involution to the product of the spherical transform of a
slice of $F_\alpha$ with the integral of $F_\beta$. The spherical function
sees only the first projection. The preceding identity now gives the
transform of $F_\alpha$ times the integral of the corresponding slice of
$F_\beta$. The denominator in this ratio is nonzero by Fubini and left
invariance, since the total integral of a correlation is the squared
absolute value of the original integral and the bump has positive mass.
This proves `sphericalTransform_slice` with a ratio independent of $\alpha$
and of the spectral variable.

The transform is integrable by `integral_sphericalTransform_correlation`.
Fourier inversion as in `KPArchWaveInversion` gives `abel_slice_zero`.
Factoring out the common ratio proves `abel_slice_cancel` for every $u,b$
under the single spectral cancellation condition of the signed pair.
