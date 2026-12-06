# The real Levi normalization of the Harris line stabilizer

For a real parabolic element \(p\), write \(c=\sqrt{|\nu(p)|}\) for its positive similitude scale and \(a(p)\) for its line scalar. A positive central scalar \(c\) has scale and line magnitude both equal to \(c\). The split exponential at \(t=\log(|a(p)|/c)\) has scale one and line magnitude \(e^t\).

Multiplying \(p\) by the inverse scalar on the left and the inverse split exponential on the right gives unit scale and line magnitude. Its image under the Levi retraction lies in `harrisRealNormalizedLevi` because the retraction fixes the diagonal data. Multiplying back by the scalar and split exponential recovers the parabolic projection of \(p\), so the remaining factor is in its kernel. This is the factorization of `HarrisRealLeviNormalizationStatement`.
