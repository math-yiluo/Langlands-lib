import Langlands.BaseChange.EllipticOrbitalIntegral
import Langlands.BaseChange.ProperInducedVanishingOrbitalStatement
import Langlands.BaseChange.PseudoCoefficientExistenceReduction
import Langlands.BaseChange.TwistedCharacter.EquivariantLine
import Langlands.JacquetLanglands.DivisionMatching

/-!
# Orbital integrals of test functions killing the properly induced characters

For a field `F` and `σ = 1 : F ≃ₐ[F] F` with `l = 1`, an element of `GL_n(F)` is σ-regular
(resp. σ-elliptic) exactly when it is regular semisimple (resp. regular elliptic), the
σ-centralizer is the centralizer, and the σ-orbital integrals are the ordinary orbital
integrals; so `SigmaOrbitalIntegralsVanishOffElliptic 1 1 μ f` implies
`OrbitalIntegralsVanishOffElliptic μ f`. With Schur's lemma, which makes every isomorphism of
an irreducible admissible representation onto its conjugate by `σ = 1` a scalar, this
specializes `ProperInducedVanishingOrbitalStatement` to `E = F`, `σ = 1`: a Schwartz–Bruhat
function on `GL_n(F)`, `0 < n`, killing the characters of the irreducible representations
parabolically induced from irreducible admissible representations of proper standard Levi
subgroups has orbital integrals vanishing off the regular elliptic set
(`orbitalIntegralsVanishOffElliptic_of_properInducedVanishing`). See the paired Markdown.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis GeneralLinear
open Langlands.QuotientIntegration Langlands.TraceFormula Langlands.JacquetLanglands

universe u uG uW

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

section Generic

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]

/-- If a twist `θ` equals the identity homomorphism, a vanishing statement for the
`θ`-orbital integrals at `δ`, quantified over all right Haar measures on the
`θ`-centralizer and all compatible quotient measures, is the same statement for the
ordinary orbital integrals at `δ`. -/
theorem orbitalIntegral_eq_zero_of_twist_eq_id {θ : G →* G} (hθ : θ = MonoidHom.id G)
    (μ : Measure G) (f : G → ℂ) (δ : G)
    (h : ∀ (μδ : Measure (twistedCentralizer θ δ)) [μδ.IsHaarMeasure] [μδ.IsMulRightInvariant]
      (νδ : Measure (LeftQuotient (twistedCentralizer θ δ))),
      IsCompatible (twistedCentralizer θ δ) μ μδ νδ → twistedOrbitalIntegral θ δ νδ f = 0)
    (μδ : Measure (twistedCentralizer (MonoidHom.id G) δ)) [μδ.IsHaarMeasure]
    [μδ.IsMulRightInvariant] (νδ : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ)))
    (hν : IsCompatible (twistedCentralizer (MonoidHom.id G) δ) μ μδ νδ) :
    orbitalIntegral δ νδ f = 0 := by
  subst hθ
  exact h μδ νδ hν

end Generic

section SigmaOne

variable {F : Type u} [Field F] {n : ℕ}

private theorem baseChange_self (γ : GeneralLinear n F) : baseChange F F n γ = γ := by
  apply Units.ext
  ext i j
  simp [baseChange_apply_apply]

private theorem cyclicNorm_one_one (δ : GeneralLinear n F) :
    cyclicNorm (1 : F ≃ₐ[F] F) 1 δ = δ := by
  simp [cyclicNorm_succ, entrywiseAut_one_apply]

/-- For `σ = 1` and `l = 1`, σ-regularity is regular semisimplicity. -/
theorem isSigmaRegular_one_one_iff (δ : GeneralLinear n F) :
    IsSigmaRegular (1 : F ≃ₐ[F] F) 1 δ ↔ IsRegularSemisimple δ := by
  constructor
  · rintro ⟨γ, ⟨g, hg⟩, hγ⟩
    rw [cyclicNorm_one_one, baseChange_self] at hg
    apply (isRegularSemisimple_conj_iff g δ).mp
    exact hg.symm ▸ hγ
  · intro hδ
    exact ⟨δ, ⟨1, by simp [cyclicNorm_one_one, baseChange_self]⟩, hδ⟩

/-- For `σ = 1` and `l = 1`, σ-ellipticity is regular ellipticity. -/
theorem isSigmaElliptic_one_one_iff (δ : GeneralLinear n F) :
    IsSigmaElliptic (1 : F ≃ₐ[F] F) 1 δ ↔ IsRegularElliptic δ := by
  constructor
  · rintro ⟨γ, ⟨g, hg⟩, hγ⟩
    rw [cyclicNorm_one_one, baseChange_self] at hg
    apply (isRegularElliptic_conj_iff g δ).mp
    exact hg.symm ▸ hγ
  · intro hδ
    exact ⟨δ, ⟨1, by simp [cyclicNorm_one_one, baseChange_self]⟩, hδ⟩

/-- The entrywise action of `σ = 1`, as a homomorphism, is the identity. -/
theorem entrywiseAut_one_toMonoidHom (n : ℕ) :
    (entrywiseAut (1 : F ≃ₐ[F] F) n).toMonoidHom = MonoidHom.id (GeneralLinear n F) :=
  MonoidHom.ext entrywiseAut_one_apply

variable [TopologicalSpace F] [IsTopologicalRing F]
  [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]

/-- For `σ = 1` and `l = 1`, vanishing of the σ-orbital integrals off the σ-elliptic set is
vanishing of the orbital integrals off the regular elliptic set. -/
theorem orbitalIntegralsVanishOffElliptic_of_sigma_one {μ : Measure (GeneralLinear n F)}
    {f : GeneralLinear n F → ℂ}
    (h : SigmaOrbitalIntegralsVanishOffElliptic (1 : F ≃ₐ[F] F) 1 μ f) :
    OrbitalIntegralsVanishOffElliptic μ f := by
  intro γ hγ hne μγ _ _ νγ hν
  have hσ := h γ ((isSigmaRegular_one_one_iff γ).2 hγ)
    (fun hell => hne ((isSigmaElliptic_one_one_iff γ).1 hell))
  exact orbitalIntegral_eq_zero_of_twist_eq_id (entrywiseAut_one_toMonoidHom n) μ f γ
    (by intro μδ i₁ i₂ νδ hνδ; exact @hσ μδ i₁ i₂ νδ hνδ) μγ νγ hν

end SigmaOne

/-! ## `ProperInducedVanishingOrbitalStatement` at `E = F`, `σ = 1` -/

/-- From `ProperInducedVanishingOrbitalStatement` at `E = F`, `σ = 1`, `l = 1`: for a
nonarchimedean local field `F` of characteristic zero and `0 < n`, a Schwartz–Bruhat function
`f` on `GL_n(F)` whose characters `tr Ind_B(Ξ)(f)` vanish for every standard block shape `B`
with at least two blocks and every irreducible admissible representation `Ξ` of the Levi
product of `B` (carrier in universe `uW`) with irreducible admissible unnormalized smooth
induction `Ind_B(Ξ)` has orbital integrals vanishing off the regular elliptic set, for any
Haar measure `μ` on `GL_n(F)`. The σ-stability and the twisting isomorphisms required by the
statement are supplied by the identity, and every twisting isomorphism is a scalar by Schur's
lemma. The descent argument behind the premise is that of the proof of Henniart–Lemaire 2011,
II.5.14, Proposition 2 (2), which the proposition applies to fixed-central-character
pseudo-coefficients. -/
theorem orbitalIntegralsVanishOffElliptic_of_properInducedVanishing
    (hgeom : ProperInducedVanishingOrbitalStatement.{u, u, uW})
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) (hn : 0 < n)
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    [T2Space (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
    [TotallyDisconnectedSpace (GeneralLinear n F)]
    (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure] (f : SchwartzBruhat (GeneralLinear n F))
    (hb : ∀ B : BlockShape n, 2 ≤ B.length →
      ∀ (X : Type uW) [AddCommGroup X] [Module ℂ X] (Ξ : Representation ℂ (B.Levi F) X),
        IsAdmissible Ξ → Ξ.IsIrreducible →
        (Induction.smoothInduced (B.parabolic F) (Ξ.comp (B.leviProjection F))).IsIrreducible →
        ∀ h : IsAdmissible
            (Induction.smoothInduced (B.parabolic F) (Ξ.comp (B.leviProjection F))),
          Character.distribution μ
            (Induction.smoothInduced (B.parabolic F) (Ξ.comp (B.leviProjection F))) h f = 0) :
    OrbitalIntegralsVanishOffElliptic μ ⇑f := by
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  obtain ⟨hborel⟩ := ‹BorelSpace (GeneralLinear (r + 1) F)›
  subst hborel
  let _ : MeasurableSpace (GeneralLinear (r + 1) F) := borel _
  have _ : BorelSpace (GeneralLinear (r + 1) F) := ⟨rfl⟩
  apply orbitalIntegralsVanishOffElliptic_of_sigma_one
  apply hgeom F F 1 1 r isCyclicAlgebra_one μ f
  intro B hB X _ _ Ξ hΞ hiΞ _ hIirr h A'
  obtain ⟨a, haA⟩ := exists_twistedDistribution_eq_smul_of_equiv μ
    (entrywiseAut (1 : F ≃ₐ[F] F) (r + 1)) h hIirr h (Representation.Equiv.refl _)
    (sigmaIntertwinerOne (r + 1) _) A'
  rw [haA, LinearMap.smul_apply, sigmaIntertwinerOne_toLinearMap, ← Module.End.one_eq_id,
    twistedDistribution_one, hb B hB X Ξ hΞ hiΞ hIirr h, smul_zero]

/-- `ProperInducedVanishingOrbitalStatement` at `E = F`, `σ = 1`, `l = 1` in untwisted form:
for every nonarchimedean local field `F` of characteristic zero, `0 < n`, Haar measure `μ` on
`GL_n(F)` (Borel σ-algebra) and Schwartz–Bruhat function `f` on `GL_n(F)` such that, for every
standard block shape `B` with at least two blocks and every irreducible admissible
representation `Ξ` of the Levi product of `B` (carrier in universe `uW`) whose unnormalized
smooth induction `Ind_B(Ξ)` from the standard upper block parabolic subgroup is irreducible,
`tr Ind_B(Ξ)(f) = 0` for every admissibility proof, the orbital integrals of `f` vanish at
every regular semisimple element that is not regular elliptic. Stated as an implication from
`ProperInducedVanishingOrbitalStatement` at the universe parameters `u, u, uW`, the Library's
form, for arbitrary compactly supported test functions, of the descent argument in the proof of
Henniart–Lemaire 2011, II.5.14, Proposition 2 (2). -/
def ProperInducedVanishingOrbitalUntwistedStatement : Prop :=
  ProperInducedVanishingOrbitalStatement.{u, u, uW} →
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ), 0 < n →
      letI : MeasurableSpace (GeneralLinear n F) := borel _
      haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
      haveI := LocalFieldTopology.generalLinear_t2Space F n
      haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
      haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
      ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure]
        (f : SchwartzBruhat (GeneralLinear n F)),
        (∀ B : BlockShape n, 2 ≤ B.length →
          ∀ (X : Type uW) [AddCommGroup X] [Module ℂ X] (Ξ : Representation ℂ (B.Levi F) X),
            IsAdmissible Ξ → Ξ.IsIrreducible →
            (Induction.smoothInduced (B.parabolic F)
              (Ξ.comp (B.leviProjection F))).IsIrreducible →
            ∀ h : IsAdmissible
                (Induction.smoothInduced (B.parabolic F) (Ξ.comp (B.leviProjection F))),
              Character.distribution μ
                (Induction.smoothInduced (B.parabolic F) (Ξ.comp (B.leviProjection F))) h f =
                0) →
          OrbitalIntegralsVanishOffElliptic μ ⇑f

/-- Proof of `ProperInducedVanishingOrbitalUntwistedStatement`, by
`orbitalIntegralsVanishOffElliptic_of_properInducedVanishing`. -/
theorem properInducedVanishingOrbitalUntwisted :
    ProperInducedVanishingOrbitalUntwistedStatement.{u, uW} := by
  intro hgeom F _ _ _ _ _ n hn
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  intro μ _ f hb
  exact orbitalIntegralsVanishOffElliptic_of_properInducedVanishing hgeom F n hn μ f hb

end Langlands.BaseChange
