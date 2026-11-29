# Reduction of the integrated main-term limit

`Langlands.Global.wavePacketMainTermLimitReduction` proves
`Langlands.Global.WavePacketMainTermLimitReductionStatement`. It uses
`StandardChamberParametrizationStatement` and `WavePacketMainTermFamilyStatement` to obtain
`WavePacketMainTermLimitStatement` with its given measures and its truncation ray \(T_j=jv_0\).

## Weyl labels and the spectral difference

For each standard \(S\) and \(t\in\Omega(P,S)\), composition and inversion of Weyl
conjugations give a bijection from \(w\in\Omega(P,P')\) to \(t'\in\Omega(P',S)\) specified
by \(t'\circ w=t\) on parameters. When \(\Omega(P,P')\) is empty, every such inner sum is
empty and both the integrated main term and its proposed limit are zero. Otherwise a real
Weyl parameter equivalence gives equality of the dimensions of the two spectral spaces.

The chamber premise identifies the pairs \((S,t)\) with the chambers \(Q\) of
\(\mathfrak a_P\) in the Euclidean root model. For spectral coordinates \(x,x'\), let
\(\lambda=i e(x)\), \(\lambda'=i e'(x')\), and let \(B_w\) be the map with
\(e'\circ B_w=w\circ e\) on real parameters. Formula (18) uses
\[
t\lambda+t'\overline{\lambda'}=t(\lambda-w^{-1}\lambda').
\]
The proof takes \(\xi\) to be the real functional of \(e(x)-w^{-1}e'(x')\) on
\(\mathfrak a_P\). Thus \(w^{-1}\lambda'\) plays the role of \(s\lambda'\) in Lapid's
same-parabolic notation, and the difference for the positive-sign kernel is
\(\lambda-s\lambda'\). Transposing \(t\) in the exponential gives
\(\exp(i\xi(Y_Q(T_j)))\). The points \(Y_Q(T_j)\) use the unshifted truncation vector
in the statement.

## The coefficient and denominator in chamber coordinates

Transport the first spectral frame to \(S\) by \(t\). In these coordinates the coroot
covolume is the product of the Gram volumes of the first spectral basis and the
central basis, times a factor from the rescaled simple roots of \(Q\). The same simple-root
factor occurs in the product of the coroot pairings that defines the denominator, leaving
\(\theta_Q(\xi)\) after cancellation. This change of frame preserves the product of the
coroot covolume and the induced inner product. A frame change multiplies the covolume by
the absolute determinant and the pairing by its reciprocal. The pairing law follows from
splitting the Levi integral into the norm-one group and the split component, where the
weight has integral one. The identities in `LocalWavePacketMainTermPointwise` give the
resulting summand equality with Lean's total division.

For each \(w\) the proof writes the weighted finite expansions as \(D_w(x)_Q(\xi)\), using
the invertible linear map from \((x,\xi)\) to \((x,x')\). Multiplication by the wave-packet
cutoffs makes the holomorphic coefficients smooth on the full real coordinates. The
product is locally zero outside the given compact support sets, so \(D_w\) has compact
support in \((x,\xi)\). At a common wall the transpose of its simple root identifies the
vanishing wall coordinate with the vanishing coroot pairing. The two transitions between
the paired Weyl labels are the same on parameters. The chamber and pairing premises then
give equality of the coefficients in the transported frames. The cutoff weights are the
same on both sides, and outside their supports both coefficients vanish. This proves
`IsFamily` for every \(x\).

## Integration along the ray and evaluation at zero

The chamber premise gives a positive orthogonal set along the closed positive ray.
Taking a common positive lower bound \(\varepsilon\) for the simple-root evaluations of
\(v_0\) gives the growth parameter \(t_j=\varepsilon j\) and the bound
\(\|Y_Q(T_j)\|\le (\|e_V v_0\|/\varepsilon)(1+t_j)\).
When the simple-root set is empty the lower bound on evaluations is vacuous and the proof
uses \(\varepsilon=1\).

Relative Weyl maps fix the central directions. At fixed \(x\) and a common central
coordinate, `exists_fixedCentralSlice` carries the second relative coordinates to the
relative space of the first Levi using the spectral difference. It pushes the supplied
measure on the second relative coordinates to a constant multiple of relative Euclidean
volume, and that constant multiplied by the full spectral and central Gram volumes is
\(|\det B_w|\).
`tendsto_integratedChamberKernels` uses the uniform Schwartz-seminorm bound of Lemma 8
on this compactly supported family and integrates the limit in \(x\). If \(n\) is the
common full spectral dimension and \(m\) the central dimension, the factor
\((2\pi)^{m-2n}\) supplies the normalization \((2\pi)^{-(n-m)}\) of the relative kernel
and \((2\pi)^{-n}\) of `spectralMeasure n`.

The proof evaluates the limit at the chamber labelled by the identity of \(\Omega(P,P)\).
At \(\xi=0\) the second coordinate is \(x'=B_w x\), with parameter \(\lambda'=w\lambda\).
On the supports the origin clause of the pairing premise gives the forward pairing of
\(M(w,\lambda)\phi(\lambda)\) with \(\phi'(w\lambda)\), expanded in the transported frame
\(e'\circ B_w\). The two weighted expressions vanish outside the supports. Converting
the pairing to \(e'\) contributes the factor \(|\det B_w|^{-1}\), which cancels the
slice factor. The remaining integral is the right side of `WavePacketMainTermLimitStatement`.

## Sources

- E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein series*,
  Clay Math. Proc. 13 (2011), §7, p. 326, equation (15) and Lemma 8, and §8, p. 328,
  equation (18) and the limit giving formula (4).
- J. Arthur, *On a family of distributions obtained from Eisenstein series II: Explicit formulas*,
  Amer. J. Math. 104 (1982), §§1–2, pp. 1292–1299, for Weyl reindexing, chamber points and
  the common-wall relation.
