# Rapid logarithmic decay of derivatives on norm-one Siegel sets

`NormOneSiegelDerivativeInterpolationStatement` is for an affine connected
reductive group scheme locally of finite type over a number field, with
smoothness witness `hsmooth` for its archimedean manifold and a closed matrix
embedding `rho`. The adelic function \(f\) is continuous and plot-smooth on
every archimedean fibre, and is right fixed by one open finite-adelic
subgroup (`IsAdelicSmoothFunction`). It is left invariant under the positive
split centre.
Assume `HasNormOneSiegelRapidDecay rho f`. On every norm-one Siegel set with
torus coordinate \(a\), this gives a bound by the square root of the modulus
\(\delta(a)\) divided by each prescribed power of the logarithmic height
\(\sigma\). Also assume that each archimedean right-orbit derivative word of
\(f\) satisfies `HasUniformSiegelTemperedBound` for a singleton family. This
gives a bound by \(\delta(a)^{1/2}\sigma^k\) on the points \(aw\) of each
weak Siegel chamber with a compact set of right factors \(w\). The exponent
may depend on the word. Then every archimedean right-orbit derivative word
of \(f\) satisfies `HasNormOneSiegelRapidDecay`.

## Proof

`normOneSiegelDerivativeInterpolation` inducts on derivative words. For the
inductive step, take the right-orbit curve of the next direction \(X\) from
`exists_ambientDirectionalCurve`. Its short arc has compact image. Projection
to the norm-one factor gives a compact set of right shifts. Left invariance
under the positive split centre, which passes to derivative words, makes the
word values on the original arc equal to those on the norm-one projection.
Right shifting enlarges the compact factors of a Siegel set and preserves
its torus coordinate. On the enlarged set, height comparison is uniform
under the shift and its inverse. The norm-one Siegel point factorization
expresses each shifted point as a torus point times a compact right factor,
so the bound for the word differentiated twice along \(X\) applies there.

On a real interval of length \(s>0\), bounds \(A\) for the value and \(B\)
for the second derivative give \(2A/s+Bs\) as a bound for the first derivative
at the left endpoint. The proof uses the mean value inequality first for the
first derivative, then for the function after subtracting its linear term.
Here, if the desired decay degree is \(n\) and the twice-differentiated word
has growth degree \(k\), the interval length is \((\varepsilon/2)/\sigma^{n+k}\),
with \(\varepsilon\) the radius of the available arc. Applying the induction
hypothesis at decay degree \(2n+k\) gives the desired bound by a constant
times \(\delta(a)^{1/2}/\sigma^n\).

## Source

P. Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics
426 (2023), 109107, Proposition 5.4 and (5.2), journal pp. 20–21, give the
rapid logarithmic decay input for wave packets. The integration by parts in
the proof of Lemma 7.4, journal pp. 31–32, motivates controlling their
derivatives. The interpolation above derives that control from rapid decay
of the function and separate tempered bounds for its derivative words.
