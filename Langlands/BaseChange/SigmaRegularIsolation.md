# Test functions with small support and nonzero σ-orbital integrals

The module `Langlands.BaseChange.SigmaRegularIsolation` defines the proposition
`SigmaRegularIsolationStatement.{u, v}` and proves it (`sigmaRegularIsolation`). Take a cyclic
algebra over a nonarchimedean local field of characteristic zero, a σ-regular point `δ₀` and a
neighbourhood `O` of `δ₀`. The statement gives a Schwartz–Bruhat function supported in `O` whose
σ-orbital integrals are nonzero near `δ₀`, for every choice of compatible measures. The module
also proves that whether a σ-orbital integral at a point vanishes does not depend on the
compatible measures (`sigmaOrbitalIntegral_ne_zero_iff_of_isCompatible`).

## Notation

- `F : Type u` is a nonarchimedean local field of characteristic zero (`IsNonarchimedeanLocalField`,
  `CharZero`).
- `E : Type v` is a commutative `F`-algebra with its module topology over `F`, and `σ : E ≃ₐ[F] E`
  makes `E` a cyclic algebra of order `l` (`IsCyclicAlgebra σ l`). This covers a cyclic field
  extension of degree `l`, the split algebra `F^l` with the cyclic shift, and `F_v ⊗_F E` at a
  place `v` of a number field for a cyclic extension `E` of it.
- `GL_n(E)` (`GeneralLinear n E`) carries the topology induced from `E` and its Borel σ-algebra.
  With these it is Hausdorff, locally compact and totally disconnected
  (`generalLinear_t2Space_of_finite`, `generalLinear_locallyCompactSpace_of_finite`,
  `generalLinear_totallyDisconnectedSpace_of_finite`).
- `x^σ` is the entrywise action `entrywiseAut σ n`. `δ` is σ-regular (`IsSigmaRegular σ l δ`) when
  its norm `δ δ^σ ⋯ δ^{σ^{l-1}}` is conjugate in `GL_n(E)` to a regular semisimple element of
  `GL_n(F)`. `IsSigmaRegularSupported σ l φ` says that `φ` vanishes outside the σ-regular set.
- `G^σ_δ(F) = {x | x⁻¹ δ x^σ = δ}` is the σ-centralizer `sigmaCentralizer σ n δ`. For a measure
  `νδ` on `G^σ_δ(F) \ GL_n(E)`, the σ-orbital integral `sigmaOrbitalIntegral σ n δ νδ φ` is
  `∫ φ(x⁻¹ δ x^σ) dνδ(x)`, a Bochner integral, which is `0` when the integrand is not integrable
  (Henniart–Lemaire I.2.4, printed pp. 15–16, where it is written `Λ^{G(E)}_σ(φ, δ)`).
- `IsCompatible (sigmaCentralizer σ n δ) μ μδ νδ` (module `Langlands.Analysis.Local.QuotientMeasure`)
  says that `νδ` is the quotient of `μ` by `μδ`. That is, `νδ` is nonzero, regular and right
  invariant, and `∫ f dμ = ∫ ∫ f(h x) dμδ(h) dνδ(x)` for compactly supported continuous `f`.

## Statement

`SigmaRegularIsolationStatement.{u, v}` says the following. Take `F`, `E`, `σ`, `l`, `n` as above,
a Haar measure `μ` on `GL_n(E)`, a σ-regular `δ₀ ∈ GL_n(E)` and a neighbourhood `O` of `δ₀`. Then
there is a Schwartz–Bruhat function `φ` on `GL_n(E)` with these properties:

- `φ` vanishes outside `O` and outside the σ-regular set.
- There is a neighbourhood `U` of `δ₀` with `∫ φ(x⁻¹ δ x^σ) dνδ(x) ≠ 0` at every `δ ∈ U`. This
  holds for every Haar measure `μδ` on `G^σ_δ(F)` that is right invariant, and every `νδ` compatible
  with `μ` and `μδ`.

## Auxiliary result

`sigmaOrbitalIntegral_ne_zero_iff_of_isCompatible`: let `F` be a second countable topological field
and `E` a finite `F`-algebra with its module topology. Assume `GL_n(E)` is Hausdorff and locally
compact, with a Borel σ-algebra. Let `μ` be a measure on `GL_n(E)` and `δ ∈ GL_n(E)`. For right
invariant Haar measures `μ₁`, `μ₂` on `G^σ_δ(F)` and quotient measures `ν₁`, `ν₂` compatible with
`(μ, μ₁)` and `(μ, μ₂)`, and for every `f`, the σ-orbital integral of `f` at `δ` for `ν₁` is
nonzero exactly when the one for `ν₂` is. Here is why:

- The σ-centralizer is closed (`isClosed_twistedCentralizer`), hence locally compact and second
  countable.
- So `μ₂ = c • μ₁` with `c ≠ 0` (`exists_eq_smul_of_isMulRightInvariant`).
- Then `c • ν₂ = ν₁` (`IsCompatible.smul_eq_smul`).
- Rescaling the quotient measure rescales the integral (`twistedOrbitalIntegral_smul_measure`).

## Proof of the statement

1. **Profile measures.** The Library theorem `regularOrbitalProfileExistence` (module
   `Langlands.BaseChange.RegularOrbitalProfileExistence`) is applied to a Haar measure on `GL_n(F)`
   and to `μ`. It gives measures `mE` over the σ-regular set `R`, meaning a right invariant Haar
   measure on each σ-centralizer and a compatible quotient measure, together with profile data
   `dE`. In particular `R` is open (`dE.isOpen`). Also, for `φ` supported in `R`, the orbital
   integrand at every point of `R` is integrable for `mE` (`dE.integrable`).
2. **The test function.** `GL_n(E)` is locally profinite
   (`generalLinear_isLocallyProfinite_of_finiteAlgebra`), so `O ∩ R` contains a compact open
   neighbourhood `C` of `δ₀`. Let `φ` be the characteristic function of `C`
   (`Hecke.TestFunction.characteristic`), and let `U = C`.
3. **Positivity for the profile measures.** Fix `δ ∈ C` and let `ν = mE.quotient δ`. The integrand
   `q ↦ φ(x⁻¹ δ x^σ)` on the coset space takes only the values `0` and `1`, and it is integrable.
   It equals `1` on the image of the open set `{x | x⁻¹ δ x^σ ∈ C}`, which contains `1`, under the
   open quotient map (`leftQuotient_isOpenQuotientMap`). That image is a nonempty open set. `ν` is
   positive on nonempty open sets (`IsCompatible.isOpenPosMeasure`), so the real part of the
   integrand has positive integral (`integral_pos_iff_support_of_nonneg`). Hence the σ-orbital
   integral is a positive real number.
4. **All compatible measures.** By the auxiliary result, the σ-orbital integral at `δ` for any
   admissible `μδ`, `νδ` is nonzero as well.

## Provenance

This is derived content, formulated for this Library. It is the σ-twisted analogue of the
positivity of orbital integrals of nonnegative test functions. That positivity is
Henniart–Lemaire, *Changement de base et induction automorphe pour `GL_n` en caractéristique non
nulle*, Mém. SMF 124 (2011), II.6.8, printed pp. 124–125, and the Library's
`orbitalIntegralPositivity` states it for ordinary orbital integrals.

The statement supplies test functions of the kind used at auxiliary places in the globalization of
Henniart–Lemaire II.6.16, printed p. 131 (PDF p. 139). There a global `δ` is chosen close to given
local points so that local σ-orbital integrals stay nonzero. Compare Arthur–Clozel, *Simple
Algebras, Base Change, and the Advanced Theory of the Trace Formula*, Annals of Math. Studies 120
(1989), Chapter 1, §6.3, printed pp. 54–57. In the proof of Theorem 6.2 (b), printed p. 56
(PDF p. 70), a global function is built from prescribed local components at places
`v₀, v₁, v₂, v₃` so that its twisted cuspidal trace is nonzero.

Differences from the sources: the sources use the functions only at particular places and
elements. Here `E` is any cyclic algebra, `δ₀` is any σ-regular point, and the conclusion holds for
all compatible measures.
