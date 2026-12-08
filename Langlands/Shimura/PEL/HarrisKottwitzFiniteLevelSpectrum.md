# Finite spectral expansion at fixed level

`HarrisHilbertSpectrum` records an orthogonal Hilbert sum of irreducible
summands of the canonical automorphic \(L^2\) space, with joint realizations
and tensor factors for their finite vectors. For a division algebra and the
rank condition in `exists_harrisHilbertSpectrum`, compactness of the
canonical quotient gives this decomposition. The choice of maximal compact
identifies its archimedean part with the compact group of the Harris charts.

At a compact open finite level \(K\), `levelCharacterIndices` selects the
summands with inverse norm-one central character and nonzero \(K\)-fixed
space for the scale-twisted finite action. A `LevelColumn` chooses a nonzero
vector in that fixed space and realizes the corresponding real column. It
records the norm-one unitary action, the full central character, and the
identification of the compact-finite part with the archimedean tensor factor.
`finite_dualLevelIndices` applies fixed-level Harish-Chandra finiteness to
the columns with the dual infinitesimal character of the irreducible
coefficient representation.

`trace_eq_sum_dualLevelIndices` assumes a centrally covariant real test.
It requires trace zero on every real representation in universe zero
with full central character \(\chi^{-1}\) and outside the dual
infinitesimal character. It also assumes finite Haar volume one for \(K\)
and compares the product Haar measure on the adelic group modulo the
positive split centre with the canonical Haar measure there. When an
adelic test has the specified norm-one average, its canonical operator
trace times that density is the finite sum of real column traces times
traces of the Hecke element on the twisted \(K\)-fixed spaces. The proof
factors the trace on each eligible summand, uses central covariance and
the level projection to discard the other summands, and applies the
vanishing hypothesis to columns outside the dual infinitesimal character.

The construction implements the finite spectral expansion preceding Hecke
isolation in Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties*, Invent. Math. 108 (1992), §4, equation (4.1) and the
proof of Lemma 4.2, pp. 660–661.
