import Langlands.Covering.KazhdanPatterson.KPRankTwoLeviTranslate
import Langlands.Covering.KazhdanPatterson.KPRankTwoInducingBasis
import Langlands.Global.AdelicInducedL2Inner
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped CategoryTheory.MonObj ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.InducedInnerProductIntegrable

private theorem preserveDensity {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {f : X → X} {w : X → ℝ≥0∞} (h : MeasurePreserving f ν ν)
    (hw : Measurable w) (he : ∀ x, w (f x) = w x) :
    MeasurePreserving f (ν.withDensity w) (ν.withDensity w) := by
  refine ⟨h.measurable, Measure.ext_of_lintegral _ fun F hF => ?_⟩
  rw [lintegral_map hF h.measurable]
  change (∫⁻ x, (F ∘ f) x ∂ν.withDensity w) = _
  rw [lintegral_withDensity_eq_lintegral_mul _ hw (hF.comp h.measurable),
    lintegral_withDensity_eq_lintegral_mul _ hw hF]
  have H := lintegral_map («μ» := ν) (hw.mul hF) h.measurable
  rw [h.map_eq] at H
  simpa only [Pi.mul_apply, he, Function.comp_apply] using H.symm

variable {F : Type} [Field F] [NumberField F]
  {G P M U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left]
  [IsAffine P.X.left] [LocallyOfFiniteType P.X.hom]
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  (p : P ⟶ G) (iU : U ⟶ P) (l : M ⟶ P)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsCompact (K : Set (AdelicGroupPoints F G)))
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs)
  (μM : Measure (AdelicGroupPoints F M)) [μM.IsHaarMeasure] {n : ℕ}
  (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P) (β : (Fin n → ℝ) → ℝ)
  (hβ : Continuous β) (hcomm : ∀ a b : AdelicGroupPoints F M, a * b = b * a)
local notation "H" => AdelicGroupPoints F G
local notation "D" => AdelicGroupPoints F M
local notation "D₁" => normOneSubgroup F M
local notation "dV" => inducedL2Measure K hK l μM e β
local notation "T" => fun a => Prod.map (id : K → K)
  (LeftCosetSpace.rightTranslate (rationalSubgroup F M) (a : D))

include hβ hcomm in
theorem measurePreserving_leviShift (a : D₁) : MeasurePreserving ((T) a) dV dV := by
  let Γ := rationalSubgroup F M
  let mm := LeftCosetSpace.discreteQuotientMeasure Γ (isDiscrete_rationalSubgroup F M) μM
  let mk := compactHaarProbability F G K hK
  let : IsProbabilityMeasure mk := compactHaarProbability_isProbabilityMeasure F G K hK
  let : IsLocallyFiniteMeasure mm := LeftCosetSpace.isLocallyFiniteMeasure_discreteQuotientMeasure
    Γ (isDiscrete_rationalSubgroup F M) μM
  let : μM.IsMulRightInvariant := ⟨fun g => by
    rw [show (· * g) = (g * ·) from funext fun x => hcomm x g]
    exact Measure.IsMulLeftInvariant.map_mul_left_eq_self g⟩
  let w (x : K × RationalQuotient F M) := ENNReal.ofReal (inducedWeight l e β x.2.out)
  have hw : Measurable w :=
    ENNReal.measurable_ofReal.comp ((measurable_inducedWeight_out l e β hβ).comp measurable_snd)
  have hT : MeasurePreserving ((T) a) (mk.prod mm) (mk.prod mm) :=
    (MeasurePreserving.id mk).prod (LeftCosetSpace.measurePreserving_rightTranslate_discrete
      Γ (isDiscrete_rationalSubgroup F M) μM a)
  refine preserveDensity hT hw ?_
  rintro ⟨k,m⟩
  change ENNReal.ofReal (inducedWeight l e β (LeftCosetSpace.rightTranslate Γ (a : D) m).out) =
    ENNReal.ofReal (inducedWeight l e β m.out)
  have hm : LeftCosetSpace.mk Γ m.out = m := Quotient.out_eq m
  conv_lhs => rw [← hm, LeftCosetSpace.rightTranslate_mk]
  rw [LeftCosetSpace.out_mk_of_invariant Γ (inducedWeight l e β)
    (fun x hx m => inducedWeight_rational_mul l e β hx m), inducedWeight, inducedWeight,
    parameterPower_map_mul_right _ l a.property, characterLog_map_mul_right l a.property]

/-- The action on the ambient weighted space of Iwasawa restrictions. -/
def leviIsometry (a : D₁) : Lp ℂ 2 dV →ₗᵢ[ℂ] Lp ℂ 2 dV :=
  Lp.compMeasurePreservingₗᵢ ℂ ((T) a) (measurePreserving_leviShift l hK μM e β hβ hcomm a)

local notation "R" => leviIsometry l hK μM e β hβ hcomm

theorem leviIsometry_one (f : Lp ℂ 2 dV) : (R) 1 f = f := by
  have he : (T) (1 : D) = id := by
    funext x
    exact Prod.ext rfl (LeftCosetSpace.rightTranslate_one _ _)
  change Lp.compMeasurePreserving _ _ f = f
  conv_rhs => rw [← Lp.compMeasurePreserving_id_apply f]
  congr 2

theorem leviIsometry_mul (a b : D₁) (f : Lp ℂ 2 dV) : (R) (a*b) f = (R) a ((R) b f) := by
  have he : (T) (↑(a * b) : D) = ((T) (b : D)) ∘ ((T) (a : D)) := by
    ext x
    · rfl
    · exact (LeftCosetSpace.rightTranslate_mul _ _ _ _).symm
  change Lp.compMeasurePreserving _ _ f = Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ f)
  rw [← Lp.compMeasurePreserving_comp_apply]
  congr 2

variable [LocallyOfFiniteType G.X.hom]

theorem leviIsometry_restriction (a : D₁) {φ : H → ℂ}
    (hφ : IsLeftInvariantUnder F G (parabolicQuotientSubgroup F p iU l) φ)
    {f : Lp ℂ 2 dV} (hf : ⇑f =ᵐ[dV] inducedRestriction K p l φ) :
    ⇑((R) a f) =ᵐ[dV] inducedRestriction K p l (leviShift p l a φ) := by
  have ht := measurePreserving_leviShift l hK μM e β hβ hcomm a
  refine (Lp.coeFn_compMeasurePreserving f ht).trans ?_
  filter_upwards [ht.quasiMeasurePreserving.ae_eq_comp hf] with z hz
  rw [hz]
  obtain ⟨k,m⟩ := z
  let Γ := rationalSubgroup F M
  let v (b : D) := φ (map F P G p (map F M P l b) * k)
  change v (LeftCosetSpace.rightTranslate Γ (a : D) m).out = _
  have hm : LeftCosetSpace.mk Γ m.out = m := Quotient.out_eq m
  conv_lhs => rw [← hm, LeftCosetSpace.rightTranslate_mk]
  rw [LeftCosetSpace.out_mk_of_invariant Γ v (fun x hx m => form_rational_mul hφ hx m k),
    hcomm m.out a]
  simp only [inducedRestriction, leviShift_apply, v, map_mul, mul_assoc]

end Langlands.KazhdanPatterson.RankTwoMoments
