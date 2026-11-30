# Elliptic orbital integrals of supercuspidal coefficients on GL(n): proof

`Langlands.JacquetLanglands.generalLinearSupercuspidalCoefficientOrbital`
proves `GeneralLinearSupercuspidalCoefficientOrbitalStatement` with both
universe parameters free. Let `F` be a nonarchimedean local field of
characteristic zero, `G = GL_n(F)` with `n > 0`, `Z` its center and `μ` a
Haar measure on the Borel space `G/Z`. Let `π` be an irreducible
supercuspidal representation that is square-integrable modulo `Z`
(`IsSquareIntegrable`), with formal degree `d` for `μ`
(`IsCentralFormalDegree`), and let `γ` be regular elliptic.
The descended integrand is `EllipticCoefficient.orbitCoefficient π v ℓ γ`
from `Langlands.JacquetLanglands.EllipticCoefficientLocalSupport`: its value
at the class of `x` is `ℓ(π((x⁻¹γx)⁻¹)v)`, so the pointwise descent clause
of the statement holds by definition. For a Haar measure `ν` on `G` and a
Schwartz–Bruhat function `f`, write `Θ(f)` for
`Character.distribution ν π _ f` and `π(f)` for the integrated action
`Hecke.integratedAction ν π _ f`.

## The smearing identity

The private lemma `exists_open_orbitIntegral_mul_trace` gives, for every
vector `v` and smooth functional `ℓ`, an open neighborhood `U'` of `γ⁻¹`
such that `orbitCoefficient π v ℓ γ` is `μ`-integrable and, for every Haar
measure `ν` on `G` and every Schwartz–Bruhat `f` supported in `U'`,

\[
\Bigl(\int_G f\,d\nu\Bigr)\Bigl(\int_{G/Z}\ell\bigl(\pi((x^{-1}\gamma x)^{-1})v\bigr)\,d\mu(xZ)\Bigr)
  = d^{-1}\,\ell(v)\,\Theta(f).
\]

`EllipticCoefficient.exists_open_eq_orbitCoefficient` supplies an open
`U ∋ γ` and a compact `C ⊆ G/Z` such that for every `g ∈ U` the function
`orbitCoefficient π v ℓ g` is supported in `C` and equals
`orbitCoefficient π v ℓ γ`. Take `U'` to be the image of `U` under
inversion. The function `orbitCoefficient π v ℓ γ` is continuous, as the
locally constant coefficient `SupercuspidalCutoff.isLocallyConstant_coeff`
composed with `EllipticCoefficient.continuous_conjugate_at`, and it has
compact support in `C`, so it is integrable.

On `G × G/Z` put `m(t, q) = f(t) · orbitCoefficient π v ℓ t⁻¹ q`. It is
continuous by `EllipticCoefficient.continuous_conjugate_inv` and supported
in `supp f × C`, so the private lemma `integrable_smearing` makes it
integrable for `ν × μ`. Mathlib's `integral_integral_swap` exchanges the
two integrations.

- Integrating over `G/Z` first: when `f(t) ≠ 0` the element `t⁻¹` lies in
  `U`, so the inner integral is `f(t) · ∫ orbitCoefficient π v ℓ γ dμ`.
  The outer integral is the left side of the identity.
- Integrating over `G` first: at the class of `x` the inner integral is
  `∫ f(t) ℓ(π(x⁻¹tx)v) dν(t) = ℓ(π(x)⁻¹ π(f) π(x) v)`. This is the
  private lemma `conjugatedTest_eq_integral`, which uses
  `Hecke.integratedAction_dual` (`Langlands.Representation.Hecke.IntegratedAction`).
  `EllipticCoefficient.exists_conjugatedTestIntegral`
  (`Langlands.JacquetLanglands.EllipticCoefficientSchur`) integrates this
  function over `G/Z` to `d⁻¹ ℓ(v) Θ(f)`.

The Schur step needs `ν` to be right invariant, which
`BaseChange.generalLinear_haar_rightInvariant`
(`Langlands.BaseChange.GeneralLinearFiniteAlgebra`) provides. Regularity of
`ν` comes from Mathlib's
`Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure`.

## The character value and the orbital formula

The representation space is nontrivial because `π` is irreducible.
`CompactCoefficientSemisimplicity.exists_smooth_dual_separating`
(`Langlands.Representation.CompactCoefficient.SemisimplicityProof`) gives a
vector `v₀` and a smooth functional `ℓ₀` with `ℓ₀(v₀) ≠ 0`. Put
`c₀ = d⁻¹ ℓ₀(v₀)`, which is nonzero because `d > 0`, and
`θ = c₀⁻¹ ∫ orbitCoefficient π v₀ ℓ₀ γ dμ`. The smearing identity for
`(v₀, ℓ₀)` gives `Θ(f) = θ ∫ f dν` for every Haar measure `ν` and every `f`
supported in its neighborhood `U` of `γ⁻¹`. This is the local character
value `HasCharacterValue π _ γ⁻¹ θ`.

For an arbitrary `v` and `ℓ` the smearing identity gives a second
neighborhood `W` of `γ⁻¹`. The Library lemma
`Langlands.JacquetLanglands.exists_isCompact_isClopen_subset`
(`Langlands.JacquetLanglands.LocalCharacter`) gives a compact open `K` with
`γ⁻¹ ∈ K ⊆ U ∩ W`. Its characteristic function
`Hecke.TestFunction.characteristic` has integral `ν(K) > 0` for the Haar
measure `ν = Measure.haar`. Both identities apply to this test function.
Cancelling `ν(K)` gives

\[
\int_{G/Z}\ell\bigl(\pi((x^{-1}\gamma x)^{-1})v\bigr)\,d\mu(xZ) = d^{-1}\,\ell(v)\,\theta,
\]

including when `ℓ(v) = 0`. So one value `θ` works for every vector and
smooth functional.

## Source

Deligne, Kazhdan and Vignéras, *Représentations des algèbres centrales
simples p-adiques* (1984), Introduction §g, formula (a), printed p. 37
(PDF p. 41 of the volume with source ID
`bdkv-1984-representations-local-field`). They state the formula for
coefficients of discrete series and attribute the orbital integrals of
coefficients to Harish-Chandra; they do not prove it there. The
normalizations are compared with the statement in
`GeneralLinearSupercuspidalCoefficientOrbitalStatement.md`. The Lean proof
uses only the supercuspidal case. It rests on three facts: the coefficients
along nearby regular elliptic conjugacy orbits are compactly supported and
locally constant (`EllipticCoefficientLocalSupport`), the smearing integrals
can be exchanged, and the defining Schur orthogonality of the formal degree
gives the integral of the conjugated finite-rank test operator
(`EllipticCoefficientSchur`).
