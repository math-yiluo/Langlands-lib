# Spectral comparison for a proper real Levi space

`RealSpectralComparisonStatement` isolates the argument following (2) in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
IX.7.4, pp. 1108–1110, also invoked in IX.7.5, pp. 1110–1111. It is an
implication for linear maps with the spectral data specified below.

* `C`, `B`, `Q` denote the ordinary compact, compact rational and rational
  theta maps into an almost compact test space `Z`. Primes denote the
  endoscopic maps. In IX.7.5 use the ordinary maps followed by transfer to
  the stable test space of the chosen datum, and the first endoscopic maps.
  `compact` and `cusp` model the compactly supported and cuspidal subspaces.
* `A` is the input space of tempered distributions with elliptic tests `ell`
  (over all components in IX.7.4). `Y π ν X` reads the Fourier coefficient
  at height `X` on the contour shifted by `ν`. The two rational maps at
  shift zero have the height formulas for `ρ` and `ρ'`, with constant term
  `R` and Levi spectral pairing `I`. In IX.7.5 the input is stable and `ρ`
  includes transfer of the distribution. `D` is the ambient coefficient
  distribution space and `L` its elliptic subspace. The difference of
  tensors on elliptic inputs must come from `U ⊗ L`.
* Assume (2), compactness of the `C` difference, cuspidality of the `B` and
  `Q` differences, and detection of cuspidal classes by the elliptic heights.
  Compact classes have entire spectra and shift-independent heights. The two
  compact rational maps satisfy deep chamber cancellation and finite polar
  bounds uniform on each fixed set of compact types, as in IX.5.10, IX.6.6
  and IX.6.11(2). Only the unshifted spectra and the stated shifted readings
  are needed. `HeightSpectrum` uses the Schwartz Fourier transform on the axis.
* The gamma presentation and the `EllipticTests` on `L` supply continuation
  data and **complex** interpolation away from exceptional hyperplanes.
  Here the distinguished distribution subspace is zero and all ambient
  tests are allowed. For general tempered inputs the statement assumes
  injectivity of the full height transform, as used in IX.5.7.

Given the indicated Fourier comparison, gamma, stability and chamber results,
the conclusion is equality of all three pairs of maps and of the two tensor
maps on all inputs. The orbital identities leading to compactness, the
descent giving cuspidality, and the interpolation and separation hypotheses
remain separate from this implication. Equality of weighted orbital integrals
also requires the geometric identity (1).
