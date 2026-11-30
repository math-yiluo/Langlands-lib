import Langlands.BaseChange.TwistedCharacter.Devissage
import Langlands.BaseChange.TwistedCharacterLocalIntegrabilityStatement
import Langlands.BaseChange.RegularSetOpenConull

/-! # Twisted distributions determined by their regular values -/

noncomputable section

namespace Langlands.BaseChange

open HarmonicAnalysis MeasureTheory JacquetLanglands

universe u v z

section Density

variable {G : Type*} [TopologicalSpace G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)

private def HasLocallyConstantDensity (R : Set G) (D : Distribution G) : Prop :=
  ∃ Θ : G → ℂ, LocallyIntegrable Θ μ ∧
    (∀ φ : SchwartzBruhat G, D φ = ∫ x, φ x * Θ x ∂μ) ∧
    ∀ x ∈ R, ∀ᶠ y in nhds x, Θ y = Θ x

private def regularDensitySubmodule (R : Set G) : Submodule ℂ (Distribution G) where
  carrier := {D | HasLocallyConstantDensity μ R D}
  zero_mem' := ⟨0, locallyIntegrable_zero, fun φ => by simp, fun _ _ => Filter.Eventually.of_forall fun _ => rfl⟩
  add_mem' := by
    rintro D₁ D₂ ⟨Θ₁, h₁, hD₁, hR₁⟩ ⟨Θ₂, h₂, hD₂, hR₂⟩
    refine ⟨Θ₁ + Θ₂, h₁.add h₂, fun φ => ?_, fun x hx => ?_⟩
    · simp only [LinearMap.add_apply, hD₁, hD₂, Pi.add_apply, mul_add]
      exact (integral_add
        (h₁.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport)
        (h₂.integrable_smul_left_of_hasCompactSupport φ.continuous φ.hasCompactSupport)).symm
    · filter_upwards [hR₁ x hx, hR₂ x hx] with y h₁y h₂y
      simp only [Pi.add_apply, h₁y, h₂y]
  smul_mem' := by
    rintro a D ⟨Θ, hΘ, hD, hR⟩
    refine ⟨a • Θ, hΘ.smul a, fun φ => ?_, fun x hx => ?_⟩
    · simp only [LinearMap.smul_apply, hD, Pi.smul_apply, smul_eq_mul, mul_left_comm (φ _) a,
        integral_const_mul]
    · filter_upwards [hR x hx] with y hy
      simp only [Pi.smul_apply, hy]

omit [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [BorelSpace G] in
private theorem hasLocalValue_of_density {D : Distribution G} {Θ : G → ℂ}
    (hD : ∀ φ : SchwartzBruhat G, D φ = ∫ x, φ x * Θ x ∂μ)
    {x : G} (hx : ∀ᶠ y in nhds x, Θ y = Θ x) : HasLocalValue μ D x (Θ x) := by
  obtain ⟨U, hUΘ, hU, hxU⟩ := eventually_nhds_iff.mp hx
  refine ⟨U, hU, hxU, fun φ hφ => ?_⟩
  rw [hD, ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  by_cases hy : φ y = 0
  · simp [hy]
  · change φ y * Θ y = Θ x * φ y
    rw [hUΘ y (hφ hy), mul_comm]

private theorem eq_of_regularDensity [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    {R : Set G} (hR : μ Rᶜ = 0) {D₁ D₂ : Distribution G}
    (h₁ : D₁ ∈ regularDensitySubmodule μ R) (h₂ : D₂ ∈ regularDensitySubmodule μ R)
    (hval : ∀ x ∈ R, ∃ c, HasLocalValue μ D₁ x c ∧ HasLocalValue μ D₂ x c) : D₁ = D₂ := by
  obtain ⟨Θ₁, _, hD₁, hl₁⟩ := h₁
  obtain ⟨Θ₂, _, hD₂, hl₂⟩ := h₂
  have hmem : ∀ᵐ x ∂μ, x ∈ R := ae_iff.mpr hR
  have hΘ : Θ₁ =ᵐ[μ] Θ₂ := hmem.mono fun x hx => by
    obtain ⟨c, hc₁, hc₂⟩ := hval x hx
    exact ((hasLocalValue_of_density μ hD₁ (hl₁ x hx)).unique hc₁).trans
      (hc₂.unique (hasLocalValue_of_density μ hD₂ (hl₂ x hx)))
  apply LinearMap.ext
  intro φ
  rw [hD₁, hD₂]
  exact integral_congr_ae (hΘ.mono fun x hx => congrArg (φ x * ·) hx)

end Density

/-- For two admissible finite-length σ-pairs on `GL_n(E)`, equality of local
values on the σ-regular set implies equality of twisted distributions, given
local integrability of the irreducible twisted characters. -/
theorem twistedDistribution_eq_of_sigmaRegularValues
    (hDensity : TwistedCharacterLocalIntegrabilityStatement.{u,v,z})
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [IsModuleTopology F E]
    (σ : E ≃ₐ[F] E) (l n : ℕ) (hE : IsCyclicAlgebra σ l)
    {V W : Type z} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (P : Representation ℂ (GeneralLinear n E) V) (hP : IsAdmissible P)
    (hPl : IsFiniteLength (MonoidAlgebra ℂ (GeneralLinear n E)) P.asModule)
    (A : SigmaIntertwiner σ n P)
    (Q : Representation ℂ (GeneralLinear n E) W) (hQ : IsAdmissible Q)
    (hQl : IsFiniteLength (MonoidAlgebra ℂ (GeneralLinear n E)) Q.asModule)
    (B : SigmaIntertwiner σ n Q) :
    haveI := LocalFieldTopology.generalLinear_t2Space E n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E n
    letI : MeasurableSpace (GeneralLinear n E) := borel _
    haveI : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
    ∀ (μ : Measure (GeneralLinear n E)) [μ.IsHaarMeasure],
    (∀ x, IsSigmaRegular σ l x → ∃ c : ℂ,
      HasLocalValue μ (twistedDistribution μ P hP A.toLinearMap) x c ∧
      HasLocalValue μ (twistedDistribution μ Q hQ B.toLinearMap) x c) →
    twistedDistribution μ P hP A.toLinearMap = twistedDistribution μ Q hQ B.toLinearMap := by
  let _ := LocalFieldTopology.generalLinear_t2Space E n
  let _ := LocalFieldTopology.generalLinear_locallyCompactSpace E n
  let _ := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E n
  let _ : MeasurableSpace (GeneralLinear n E) := borel _
  let _ : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
  intro μ hμ hval
  let R := {x : GeneralLinear n E | IsSigmaRegular σ l x}
  let L := regularDensitySubmodule μ R
  have hirr (D : SmoothRep.{0,v,z} ℂ (GeneralLinear n E)) (hD : D.IsAdmissible)
      (hi : D.IsIrreducible) (AD : SigmaIntertwiner σ n D.representation) :
      twistedDistribution μ D.representation hD AD.toLinearMap ∈ L := by
    obtain ⟨Θ, hΘ, hl⟩ := hDensity F E σ l n hE D.representation hD hi AD
    exact ⟨Θ, (hΘ μ).1, (hΘ μ).2, hl⟩
  have hp := twistedDistribution_mem_of_finiteLength μ (entrywiseAut σ n) L
    (SmoothRep.of P hP.1) hP hPl A (fun D hD hi _ AD => hirr D hD hi AD)
  have hq := twistedDistribution_mem_of_finiteLength μ (entrywiseAut σ n) L
    (SmoothRep.of Q hQ.1) hQ hQl B (fun D hD hi _ AD => hirr D hD hi AD)
  exact eq_of_regularDensity μ (R := R) ((sigmaRegularOpenConull F E σ l n hE).2 μ) hp hq hval

end Langlands.BaseChange
