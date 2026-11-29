# Nonzero σ-orbital integrals on an open set from local integrability of twisted characters

The module `Langlands.BaseChange.TwistedTraceOrbitalNonvanishingReduction` states and proves that
the local integrability of twisted characters implies that a nonzero twisted trace forces nonzero
σ-orbital integrals on a nonempty open set of σ-regular elements. Along the way it proves that the
normalized σ-orbital integrals of an arbitrary Schwartz–Bruhat function are locally constant on the
σ-regular set.

## Statement

`TwistedTraceOrbitalNonvanishingReductionStatement.{u, v, uW}` is the implication

`TwistedCharacterLocalIntegrabilityStatement.{u, v, uW} → TwistedTraceOrbitalNonvanishingStatement.{u, v, uW}`

with the same three universe parameters in the premise and in the conclusion (the field `F`, the
cyclic algebra `E` and the representation space `W`). Both propositions are in the Library:

- `TwistedCharacterLocalIntegrabilityStatement` (module
  `Langlands.BaseChange.TwistedCharacterLocalIntegrabilityStatement`): for a nonarchimedean local
  field `F` of characteristic zero, a cyclic `F`-algebra `E` of group `⟨σ⟩` of order `l` and an
  irreducible admissible representation `τ` of `GL_n(E)` with an isomorphism `A` of `τ` onto `τ^σ`,
  the twisted character `φ ↦ tr(τ(φ) ∘ A)` is represented by a function `Θ`, locally integrable
  for every Haar measure, that is locally constant near every σ-regular element (Clozel 1987,
  Theorem 1; Arthur–Clozel 1989, Chapter 1, Proposition 2.2).
- `TwistedTraceOrbitalNonvanishingStatement` (module
  `Langlands.BaseChange.TwistedTraceOrbitalNonvanishingStatement`): in the same situation, for every
  Haar measure `μ` on `GL_n(E)` and every Schwartz–Bruhat `φ` with `tr(τ(φ) ∘ A) ≠ 0`, there is a
  nonempty open set of σ-regular elements `δ` at which `∫ φ(x⁻¹ δ x^σ) dνδ(x) ≠ 0` for every Haar
  measure `μδ` on the σ-centralizer that is right invariant and every quotient measure `νδ`
  compatible with `μ` and `μδ`.

The theorem `twistedTraceOrbitalNonvanishingReduction` proves the implication.

## Auxiliary results

- `isLocallyConstant_sigmaOrbitalIntegral_of_profileData`: let `E` be a cyclic algebra over a
  nonarchimedean local field `F`, let `mE` be a family of centralizer and compatible quotient
  measures over the σ-regular set (`RegularOrbitalMeasures`, module
  `Langlands.BaseChange.RegularOrbitalProfiles`) and let `dE : RegularOrbitalProfileData mE pE`.
  Then for every Schwartz–Bruhat `φ`, not necessarily supported in the σ-regular set, the function
  `δ ↦ ∫ φ(x⁻¹ δ x^σ) d(mE.quotient δ)(x)` on the σ-regular set is locally constant. The profile
  data give this only for `φ` supported in the σ-regular set. The extension uses the continuous
  invariant `a(g)` = the coefficients of the characteristic polynomial of the norm `N(g)`
  (`coefficients ∘ cyclicNorm σ l`). It is constant on σ-conjugacy classes
  (`coefficients_cyclicNorm_conj`), and its fibre through a σ-regular `δ` is the σ-conjugacy class
  of `δ`. That last fact is the private lemma `exists_twistedConj_of_norm_coefficients_eq'`: two
  regular semisimple elements of `GL_n(F)` with the same characteristic polynomial are conjugate
  (`exists_matrix_conj_of_charpoly_eq_of_separable`), and by the Library's `cyclicNormLemma`
  elements of `GL_n(E)` with conjugate norms are σ-conjugate. Near a σ-regular `r`, the private
  lemma `isLocallyConstant_twistedOrbitalIntegral_of_invariantCutoff` takes a compact open
  `K ∋ r` inside the open σ-regular set and the set `C = a⁻¹(a(K))`. `C` is closed (`a(K)` is
  compact) and equals the union of the σ-conjugates of `K`, so it is open, contained in the
  σ-regular set, and stable under σ-conjugation. The test `1_C · φ` is then supported in the
  σ-regular set and has the same σ-orbital integrals as `φ` at the points of `C`, so the local
  constancy of the profile data for `1_C · φ` gives that of `φ` on a neighbourhood of `r`. The
  module `Langlands.BaseChange.ConcordanceLocallyConstantOfProfiles` uses the same cutoff for
  ordinary and twisted profiles in its private lemmas.

## Proof of the implication

Fix `F`, `E`, `σ`, `l`, `n`, `τ`, `A`, a Haar measure `μ` on `GL_n(E)` (Borel σ-algebra) and a
Schwartz–Bruhat `φ` with `tr(τ(φ) ∘ A) ≠ 0`. Let `Θ` be the function supplied by
`TwistedCharacterLocalIntegrabilityStatement`, so that `tr(τ(f) ∘ A) = ∫ f Θ dμ` for every test
function `f`.

1. **`Θ` is σ-conjugation invariant on the σ-regular set.** For σ-regular `δ` and any `x`, the
   element `x⁻¹ δ x^σ` is σ-regular (`IsNormAssociated.twistedConj`). By local constancy, the
   twisted distribution has the local values `Θ(δ)` at `δ` and `Θ(x⁻¹ δ x^σ)` at `x⁻¹ δ x^σ`
   (`IsTwistedCharacterFunction.hasTwistedCharacterValue`). Local values are carried along
   σ-conjugation (`HasTwistedCharacterValue.twistedConj`, from `A ∘ τ(g) = τ(g^σ) ∘ A`), and local
   values are unique (`HasTwistedCharacterValue.unique`), so `Θ(x⁻¹ δ x^σ) = Θ(δ)`.
2. **Some σ-regular `δ₀` has a nonzero σ-orbital integral.** Suppose not: at every σ-regular `δ`,
   for every admissible `μδ` and compatible `νδ`, the σ-orbital integral of `φ` vanishes. The
   function `φ Θ` is integrable (`Θ` is locally integrable and `φ` is continuous with compact
   support). By step 1 its orbit function on `G^σ_δ(F) \ GL_n(E)` is `Θ(δ)` times that of `φ`, so its
   σ-orbital integrals vanish too. The Library theorem
   `integral_eq_zero_of_sigmaOrbitalIntegral_eq_zero` (module
   `Langlands.BaseChange.SigmaDiscreteEllipticNonvanishingReduction`) then gives
   `∫ φ Θ dμ = 0`, that is, `tr(τ(φ) ∘ A) = 0`, a contradiction.
3. **Normalized measures.** The Library theorem `regularOrbitalProfileExistence` (module
   `Langlands.BaseChange.RegularOrbitalProfileExistence`), applied with a Haar measure on `GL_n(F)`
   and with `μ`, supplies centralizer and compatible quotient measures `mE` over the σ-regular set
   with profile data `dE`.
4. **Nonvanishing does not depend on the measures.** At a σ-regular `r`, the σ-centralizer is
   closed (`isClosed_twistedCentralizer`, since `x ↦ x^σ` is continuous by
   `continuous_entrywiseAut`), so it is locally compact and second countable. Two right-invariant
   Haar measures `μδ` and `mE.centralizer r` on it are proportional, with a factor `c ≠ 0`
   (`exists_eq_smul_of_isMulRightInvariant`). By `IsCompatible.smul_eq_smul` (module
   `Langlands.Analysis.Local.QuotientCompatibleScaling`) the compatible quotient measures satisfy
   `c • mE.quotient r = νδ`. By `twistedOrbitalIntegral_smul_measure` the two σ-orbital integrals
   differ by the factor `c`, so one is nonzero exactly when the other is.
5. **The open set.** By steps 2 and 4, `δ₀` has a nonzero σ-orbital integral for `mE`. By
   `isLocallyConstant_sigmaOrbitalIntegral_of_profileData` there is an open neighbourhood `V` of
   `δ₀` in the σ-regular set on which the σ-orbital integral for `mE` is constant. The set
   `U = V`, as a subset of `GL_n(E)`, is open because the σ-regular set is open
   (`RegularOrbitalProfileData.isOpen`), and it contains `δ₀`. At every `δ ∈ U` and for every
   admissible `μδ`, `νδ`, step 4 reduces the claim to the σ-orbital integral for `mE`, which equals
   the nonzero value at `δ₀`.

## Sources

The argument is the one behind Henniart–Lemaire, *Changement de base et induction automorphe pour
`GL_n` en caractéristique non nulle*, Mém. SMF 124 (2011), II.6.16, printed p. 131 (a point `δ₀`
with `Λ_σ(φ, δ₀) ≠ 0` and nearby points with the same property), and Arthur–Clozel, *Simple
Algebras, Base Change, and the Advanced Theory of the Trace Formula*, Annals of Math. Studies 120
(1989), Chapter 1, the proof of Proposition 2.7, printed pp. 16–17 (twisted orbital integrals are
smooth on the σ-regular set). In the sources, the first point comes from the twisted Weyl
integration formula (Henniart–Lemaire II.2.10, formula (1), printed pp. 70–72). The Lean proof uses
instead the Library's comparison of integrals of concordant functions, through
`integral_eq_zero_of_sigmaOrbitalIntegral_eq_zero`.
