import Langlands.BaseChange.OrbitalIntegral
import Langlands.BaseChange.CentralScalarTranslation
import Langlands.BaseChange.SigmaIntertwinerSchur
import Langlands.JacquetLanglands.PadicSquareIntegrabilityComparison
import Langlands.Representation.Classification.GenericEllipticCharacter
import Langlands.Analysis.Local.QuotientMeasureEquiv

/-!
# Concordance is preserved by translation by scalars

If `φ` on `GL_n(E)` and `f` on `GL_n(F)` are concordant, so are `x ↦ φ(z x)` and
`x ↦ f(z^l x)` for every `z ∈ F^×`, the scalar `z` being viewed in `GL_n(E)` through `F → E`.
See `ConcordantScalarTranslate.md`.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory MeasureTheory.Measure Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.JacquetLanglands

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe uG

set_option linter.unusedSectionVars false

section Generic

variable {G : Type uG} [Group G]

/-- Twisted centralizers are unchanged by central translation of the element. -/
theorem twistedCentralizer_central_mul {Θ : Type*} [FunLike Θ G G] [MonoidHomClass Θ G G]
    (θ : Θ) {t : G} (ht : t ∈ Subgroup.center G) (δ : G) :
    twistedCentralizer θ (t * δ) = twistedCentralizer θ δ := by
  ext x
  rw [mem_twistedCentralizer, mem_twistedCentralizer]
  have hc : x⁻¹ * t = t * x⁻¹ := Subgroup.mem_center_iff.mp ht x⁻¹
  have hx : x⁻¹ * (t * δ) * θ x = t * (x⁻¹ * δ * θ x) := by
    rw [← mul_assoc x⁻¹ t δ, hc]
    group
  rw [hx]
  constructor
  · intro h
    exact mul_left_cancel h
  · intro h
    rw [h]

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- The coset spaces of two equal subgroups. -/
def leftQuotientEquivOfEq {H₁ H₂ : Subgroup G} (h : H₁ = H₂) :
    LeftQuotient H₁ ≃ₜ LeftQuotient H₂ :=
  Homeomorph.Quotient.congr (Homeomorph.refl G) (by
    intro x y
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply, h]
    rfl)

@[simp] theorem leftQuotientEquivOfEq_mk {H₁ H₂ : Subgroup G} (h : H₁ = H₂) (x : G) :
    leftQuotientEquivOfEq h (Quotient.mk _ x) = Quotient.mk _ x := rfl

/-- Equal subgroups as isomorphic topological groups. -/
def subgroupContinuousMulEquivOfEq {H₁ H₂ : Subgroup G} (h : H₁ = H₂) : H₁ ≃ₜ* H₂ :=
  subgroupContinuousMulEquiv (ContinuousMulEquiv.refl G) H₁ H₂ (fun x => by rw [h]; rfl)

@[simp] theorem subgroupContinuousMulEquivOfEq_coe {H₁ H₂ : Subgroup G} (h : H₁ = H₂)
    (x : H₁) : (subgroupContinuousMulEquivOfEq h x : G) = x := rfl

variable [MeasurableSpace G] [BorelSpace G]

theorem isCompatible_of_eq {H₁ H₂ : Subgroup G} (h : H₁ = H₂) (μG : Measure G)
    (μH : Measure H₁) [IsMulRightInvariant μH] (ν : Measure (LeftQuotient H₁))
    (hc : IsCompatible H₁ μG μH ν) :
    let := isMulRightInvariant_map (subgroupContinuousMulEquivOfEq h) μH
    IsCompatible H₂ μG (Measure.map (subgroupContinuousMulEquivOfEq h) μH)
      (Measure.map (leftQuotientEquivOfEq h) ν) := by
  have := isCompatible_map_equiv (ContinuousMulEquiv.refl G) H₁ H₂
    (subgroupContinuousMulEquivOfEq h) (fun _ => rfl) (leftQuotientEquivOfEq h) (fun _ => rfl)
    μG μH ν hc
  rwa [show Measure.map (ContinuousMulEquiv.refl G) μG = μG from Measure.map_id] at this

/-- The twisted orbital integral at a central translate of `δ` is the twisted orbital integral at
`δ` of the translated function, for the transported quotient measure. -/
theorem twistedOrbitalIntegral_central_mul {Θ : Type*} [FunLike Θ G G] [MonoidHomClass Θ G G]
    (θ : Θ) {t : G} (ht : t ∈ Subgroup.center G) (δ : G)
    (ν : Measure (LeftQuotient (twistedCentralizer θ δ))) (F : G → ℂ) :
    twistedOrbitalIntegral θ (t * δ)
        (Measure.map (leftQuotientEquivOfEq (twistedCentralizer_central_mul θ ht δ).symm) ν) F =
      twistedOrbitalIntegral θ δ ν (fun x => F (t * x)) := by
  unfold twistedOrbitalIntegral
  rw [show Measure.map (leftQuotientEquivOfEq (twistedCentralizer_central_mul θ ht δ).symm) ν =
      Measure.map (leftQuotientEquivOfEq
        (twistedCentralizer_central_mul θ ht δ).symm).toMeasurableEquiv ν from rfl,
    integral_map_equiv]
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h x =>
    change F (x⁻¹ * (t * δ) * θ x) = F (t * (x⁻¹ * δ * θ x))
    have hc : x⁻¹ * t = t * x⁻¹ := Subgroup.mem_center_iff.mp ht x⁻¹
    rw [← mul_assoc x⁻¹ t δ, hc]
    group

end Generic

section Concordance

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  {E : Type*} [CommRing E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
  {n : ℕ}
  [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
  [MeasurableSpace (GeneralLinear n E)] [BorelSpace (GeneralLinear n E)]

theorem continuous_baseChange_GL [ContinuousSMul F E] : Continuous (baseChange F E n) := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact Units.continuous_val.matrix_map (continuous_algebraMap F E)
  · exact Units.continuous_coe_inv.matrix_map (continuous_algebraMap F E)

theorem baseChange_scalar_mem_center (z : Fˣ) :
    baseChange F E n (GeneralLinear.scalar z) ∈ Subgroup.center (GeneralLinear n E) := by
  rw [show baseChange F E n (GeneralLinear.scalar z) =
      GeneralLinear.scalar (Units.map (algebraMap F E).toMonoidHom z) from
    Matrix.GeneralLinearGroup.map_scalar (algebraMap F E) z]
  exact Subgroup.mem_center_iff.mpr fun g => (Matrix.GeneralLinearGroup.scalar_commute _ g).symm

theorem cyclicNorm_baseChange_scalar_mul (σ : E ≃ₐ[F] E) (l : ℕ) (z : Fˣ)
    (δ : GeneralLinear n E) :
    cyclicNorm σ l (baseChange F E n (GeneralLinear.scalar z) * δ) =
      cyclicNorm σ l δ * baseChange F E n (GeneralLinear.scalar (z ^ l)) := by
  have hc := Subgroup.mem_center_iff.mp (baseChange_scalar_mem_center (E := E) (n := n) z) δ
  rw [← hc, cyclicNorm_mul_baseChange σ l δ _ (Commute.symm hc.symm), map_pow, map_pow]

theorem IsNormAssociated.baseChange_scalar_mul {σ : E ≃ₐ[F] E} {l : ℕ}
    {δ : GeneralLinear n E} {γ : GeneralLinear n F} (h : IsNormAssociated σ l δ γ) (z : Fˣ) :
    IsNormAssociated σ l (baseChange F E n (GeneralLinear.scalar z) * δ)
      (GeneralLinear.scalar (z ^ l) * γ) := by
  obtain ⟨g, hg⟩ := h
  refine ⟨g, ?_⟩
  rw [cyclicNorm_baseChange_scalar_mul, map_mul]
  rw [← hg]
  calc g⁻¹ * (cyclicNorm σ l δ * baseChange F E n (GeneralLinear.scalar (z ^ l))) * g
      = g⁻¹ * cyclicNorm σ l δ * (baseChange F E n (GeneralLinear.scalar (z ^ l)) * g) := by
        group
    _ = g⁻¹ * cyclicNorm σ l δ * (g * baseChange F E n (GeneralLinear.scalar (z ^ l))) := by
        rw [(Subgroup.mem_center_iff.mp
          (baseChange_scalar_mem_center (E := E) (n := n) (z ^ l)) g)]
    _ = baseChange F E n (GeneralLinear.scalar (z ^ l)) * (g⁻¹ * cyclicNorm σ l δ * g) := by
        rw [← mul_assoc, (Subgroup.mem_center_iff.mp
          (baseChange_scalar_mem_center (E := E) (n := n) (z ^ l))
          (g⁻¹ * cyclicNorm σ l δ * g))]

theorem not_isNorm_scalar_mul {σ : E ≃ₐ[F] E} {l : ℕ} {γ : GeneralLinear n F}
    (h : ¬ IsNorm σ l γ) (z : Fˣ) : ¬ IsNorm σ l (GeneralLinear.scalar (z ^ l) * γ) := by
  rintro ⟨δ, hδ⟩
  apply h
  refine ⟨baseChange F E n (GeneralLinear.scalar z⁻¹) * δ, ?_⟩
  have := hδ.baseChange_scalar_mul z⁻¹
  rwa [← mul_assoc, ← map_mul, ← mul_pow, inv_mul_cancel, one_pow, map_one, one_mul] at this

variable [IsTopologicalGroup (GeneralLinear n F)] [IsTopologicalGroup (GeneralLinear n E)]
  [ContinuousSMul F E]

/-- Translation by a scalar `z ∈ F^×` upstairs and by `z^l` downstairs preserves concordance. -/
theorem AreConcordant.scalar_translate {σ : E ≃ₐ[F] E} {l : ℕ}
    {μF : Measure (GeneralLinear n F)} {μE : Measure (GeneralLinear n E)}
    {φ : GeneralLinear n E → ℂ} {f : GeneralLinear n F → ℂ}
    (h : AreConcordant σ l μF μE φ f) (z : Fˣ) :
    AreConcordant σ l μF μE (fun x => φ (baseChange F E n (GeneralLinear.scalar z) * x))
      (fun x => f (GeneralLinear.scalar (z ^ l) * x)) := by
  set t := baseChange F E n (GeneralLinear.scalar z) with ht_def
  set s : GeneralLinear n F := GeneralLinear.scalar (z ^ l) with hs_def
  have ht : t ∈ Subgroup.center (GeneralLinear n E) := baseChange_scalar_mem_center z
  have hs : s ∈ Subgroup.center (GeneralLinear n F) :=
    Subgroup.mem_center_iff.mpr fun g => (Matrix.GeneralLinearGroup.scalar_commute _ g).symm
  refine ⟨?_, ?_⟩
  · intro γ hγ hnot μγ _ _ νγ hc
    have h₂ := twistedCentralizer_central_mul (MonoidHom.id (GeneralLinear n F)) hs γ
    let := isMulRightInvariant_map (subgroupContinuousMulEquivOfEq h₂.symm) μγ
    have : (Measure.map (subgroupContinuousMulEquivOfEq h₂.symm) μγ).IsHaarMeasure :=
      (subgroupContinuousMulEquivOfEq h₂.symm).isHaarMeasure_map μγ
    have hc' := isCompatible_of_eq h₂.symm μF μγ νγ hc
    have hvan := h.1 (s * γ) (isRegularSemisimple_scalar_mul hγ (z ^ l))
      (not_isNorm_scalar_mul hnot z) _ _ hc'
    exact (twistedOrbitalIntegral_central_mul (MonoidHom.id (GeneralLinear n F)) hs γ νγ f).symm.trans
      hvan
  · intro δ γ hassoc hγ μδ _ _ μγ _ _ νδ νγ hcδ hcγ hAM
    have h₁ := twistedCentralizer_central_mul (entrywiseAut σ n) ht δ
    have h₂ := twistedCentralizer_central_mul (MonoidHom.id (GeneralLinear n F)) hs γ
    let := isMulRightInvariant_map (subgroupContinuousMulEquivOfEq h₁.symm) μδ
    have : (Measure.map (subgroupContinuousMulEquivOfEq h₁.symm) μδ).IsHaarMeasure :=
      (subgroupContinuousMulEquivOfEq h₁.symm).isHaarMeasure_map μδ
    let := isMulRightInvariant_map (subgroupContinuousMulEquivOfEq h₂.symm) μγ
    have : (Measure.map (subgroupContinuousMulEquivOfEq h₂.symm) μγ).IsHaarMeasure :=
      (subgroupContinuousMulEquivOfEq h₂.symm).isHaarMeasure_map μγ
    have hcδ' := isCompatible_of_eq h₁.symm μE μδ νδ hcδ
    have hcγ' := isCompatible_of_eq h₂.symm μF μγ νγ hcγ
    have hAM' : IsAssociatedMeasure σ l (t * δ) (s * γ)
        (Measure.map (subgroupContinuousMulEquivOfEq h₁.symm) μδ)
        (Measure.map (subgroupContinuousMulEquivOfEq h₂.symm) μγ) := by
      obtain ⟨x, hx, hmeas⟩ := hAM
      refine ⟨x, ?_, ?_⟩
      · rw [cyclicNorm_baseChange_scalar_mul, map_mul]
        calc x⁻¹ * (cyclicNorm σ l δ * baseChange F E n s) * x
            = (x⁻¹ * cyclicNorm σ l δ * x) * baseChange F E n s := by
              have hb := Subgroup.mem_center_iff.mp
                (baseChange_scalar_mem_center (E := E) (n := n) (z ^ l)) x
              calc x⁻¹ * (cyclicNorm σ l δ * baseChange F E n s) * x
                  = x⁻¹ * cyclicNorm σ l δ * (baseChange F E n s * x) := by group
                _ = x⁻¹ * cyclicNorm σ l δ * (x * baseChange F E n s) := by rw [hb]
                _ = _ := by group
          _ = baseChange F E n γ * baseChange F E n s := by rw [hx]
          _ = baseChange F E n s * baseChange F E n γ := by
              rw [Subgroup.mem_center_iff.mp
                (baseChange_scalar_mem_center (E := E) (n := n) (z ^ l)) (baseChange F E n γ)]
      · have hm1 : Measurable (fun c : sigmaCentralizer σ n δ =>
            x⁻¹ * (c : GeneralLinear n E) * x) :=
          ((continuous_const.mul continuous_subtype_val).mul continuous_const).measurable
        have hm2 : Measurable (fun t : glCentralizer γ => baseChange F E n (t : GeneralLinear n F)) :=
          (continuous_baseChange_GL.comp continuous_subtype_val).measurable
        have he1 : Measurable (subgroupContinuousMulEquivOfEq h₁.symm :
            sigmaCentralizer σ n δ → twistedCentralizer (entrywiseAut σ n) (t * δ)) :=
          (subgroupContinuousMulEquivOfEq h₁.symm).continuous.measurable
        have he2 : Measurable (subgroupContinuousMulEquivOfEq h₂.symm :
            glCentralizer γ → twistedCentralizer (MonoidHom.id (GeneralLinear n F)) (s * γ)) :=
          (subgroupContinuousMulEquivOfEq h₂.symm).continuous.measurable
        have hm1' : Measurable (fun c : twistedCentralizer (entrywiseAut σ n) (t * δ) =>
            x⁻¹ * (c : GeneralLinear n E) * x) :=
          ((continuous_const.mul continuous_subtype_val).mul continuous_const).measurable
        have hm2' : Measurable (fun c : twistedCentralizer (MonoidHom.id (GeneralLinear n F))
            (s * γ) => baseChange F E n (c : GeneralLinear n F)) :=
          (continuous_baseChange_GL.comp continuous_subtype_val).measurable
        rw [Measure.map_map hm1' he1, Measure.map_map hm2' he2]
        exact hmeas
    have hconc := h.2 (t * δ) (s * γ) (hassoc.baseChange_scalar_mul z)
      (isRegularSemisimple_scalar_mul hγ (z ^ l)) _ _ _ _ hcδ' hcγ' hAM'
    exact (twistedOrbitalIntegral_central_mul (entrywiseAut σ n) ht δ νδ φ).symm.trans
      (hconc.trans (twistedOrbitalIntegral_central_mul (MonoidHom.id (GeneralLinear n F)) hs γ
        νγ f))

end Concordance

end Langlands.BaseChange
