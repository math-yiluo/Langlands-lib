import Langlands.Automorphic.GroupSchemeParabolicL2ClosednessProof
import Langlands.Automorphic.GroupSchemeFullAEL2ContinuousCuspidality
import Langlands.Automorphic.GroupSchemeNormOnePartialConvolution

/-! # Smoothing a vanishing period along one parabolic -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported InnerProductSpace

set_option autoImplicit false

namespace Langlands.Automorphic.GroupSchemeFunctions

open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.PositiveRealTorus Langlands.GroupScheme

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
  (hPD : ParabolicDynamicStatement.{u}) (hG : IsConnectedReductive G)
  (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
  (hi : Function.Injective (characterRestrict i)) [(characterRestrict i).range.FiniteIndex]
  (I : Type u) [Fintype I] (e : T.toGrp ≅ splitTorus (Spec (CommRingCat.of F)) I)
  (hc : IsCentral i)
  [(Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant]
  (P : ProperRationalParabolic G)

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => positiveRationalSubgroup F G T i
local notation "Q" => PositiveRationalQuotient F G T i
local notation "μQ" => positiveRationalQuotientHaarMeasure F G T i
local notation "μG₁" => (Measure.haar : Measure (normOneSubgroup F G))
local notation "μA" => (Measure.haar : Measure A)
local notation "V" => Lp ℂ 2 μQ
local notation "period" => properParabolicPositivePeriod F G hPD hG T i P
local notation "hR" => haarQuotientMeasureRightInvariant F G T i hi I e hc
local notation "ct" => constantTerm F G (properRationalParabolicRadicals hPD hG P)
  (properParabolicQuotientMeasure F G hPD hG P)

include hi I e hc in
/-- Compactly supported continuous tests detect the almost-everywhere vanishing of one period. -/
theorem properParabolicPositivePeriod_ae_eq_zero_iff_tests (v : V) :
    period v =ᵐ[μG₁] 0 ↔
      ∀ f : C_c(normOneSubgroup F G, ℂ), (∫ g, star (f g) * period v g ∂μG₁) = 0 := by
  have hloc := (groupSchemeParabolicL2Closedness F G hPD hG T i hi I e hc).1 P v
  exact (Langlands.Analysis.compactTestSeparation μG₁ _ hloc.2).2

include hi I e hc in
/-- Almost-everywhere vanishing along one fixed parabolic is closed in the ambient L² space. -/
theorem isClosed_zeroProperParabolicPositivePeriod :
    IsClosed {v : V | period v =ᵐ[μG₁] 0} := by
  choose ℓ hℓ using (groupSchemeParabolicL2Closedness F G hPD hG T i hi I e hc).2.1 P
  have hset : {v : V | period v =ᵐ[μG₁] 0} =
      ⋂ f, {v : V | ℓ f v = 0} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    rw [properParabolicPositivePeriod_ae_eq_zero_iff_tests F G hPD hG T i hi I e hc P v]
    exact forall_congr' fun f => by rw [(hℓ f v).2]
  rw [hset]
  exact isClosed_iInter fun f => isClosed_eq (ℓ f).continuous continuous_const

/-- The kernel of a single period is stable under every adelic right translation. -/
theorem properParabolicPositivePeriod_rightTranslate_ae_zero (a : A) (v : V)
    (hv : period v =ᵐ[μG₁] 0) :
    period (quotientL2RightTranslate F G T i μQ hR a v) =ᵐ[μG₁] 0 := by
  let w := quotientL2RightTranslate F G T i μQ hR a v
  let φ : Q → ℂ := fun q => v (LeftCosetSpace.rightTranslate Γ a q)
  have heq : (w : Q → ℂ) =ᵐ[μQ] φ := coeFn_quotientL2RightTranslate F G T i μQ hR a v
  have hcompare := properParabolicPositivePeriod_congr_ae F G hPD hG T i hi I e hc P w φ
    (Lp.stronglyMeasurable w) ((Lp.stronglyMeasurable v).comp_measurable (hR a).measurable) heq
  let mp := measurePreserving_mul_right μG₁ (normOneProjection F G T i hi I e hc a)
  filter_upwards [hcompare, mp.quasiMeasurePreserving.ae hv] with g hg hga
  change period w g = 0
  rw [hg.2]
  exact (properParabolicPositivePeriod_rightTranslate F G hPD hG T i hi I e hc P v a g).trans hga

/-- Integration of the right action against an integrable scalar kernel preserves the
vanishing of the fixed period. -/
theorem properParabolicPositivePeriod_integratedAction_ae_zero
    (ν : Measure A) (k : A → ℂ) (hk : Integrable k ν) (v : V)
    (hv : period v =ᵐ[μG₁] 0) :
    period (haarQuotientL2IntegratedAction F G T i hi I e hc ν k hk v) =ᵐ[μG₁] 0 := by
  apply (properParabolicPositivePeriod_ae_eq_zero_iff_tests F G hPD hG T i hi I e hc P _).2
  intro f
  obtain ⟨ℓ, hℓ⟩ := (groupSchemeParabolicL2Closedness F G hPD hG T i hi I e hc).2.1 P f
  rw [← (hℓ _).2, haarQuotientL2IntegratedAction_apply,
    ← ℓ.integral_comp_comm (haarQuotientL2ActionIntegrand_integrable F G T i hi I e hc ν k hk v)]
  have hzero (a : A) : ℓ (quotientL2RightTranslate F G T i μQ hR a v) = 0 :=
    (hℓ _).2.trans ((properParabolicPositivePeriod_ae_eq_zero_iff_tests
      F G hPD hG T i hi I e hc P _).1
        (properParabolicPositivePeriod_rightTranslate_ae_zero F G hPD hG T i hi I e hc P a v hv) f)
  have heq : (fun a => ℓ (k a • quotientL2RightTranslate F G T i μQ hR a v)) =
      (fun _ : A => (0 : ℂ)) := by
    funext a
    simp only [map_smul, hzero, smul_zero]
  change (∫ a, ℓ (k a • quotientL2RightTranslate F G T i μQ hR a v) ∂ν) = 0
  rw [heq, integral_zero]

include hi I e hc in
omit [(Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant] in
/-- A continuous quotient representative of a class with zero period has a pointwise
zero constant term on the full adelic group. -/
theorem constantTerm_eq_zero_of_properParabolicPositivePeriod_ae_zero
    (f : C(Q, ℂ)) (v : V) (hf : (v : Q → ℂ) =ᵐ[μQ] f)
    (hv : period v =ᵐ[μG₁] 0) (a : A) :
    ct (positiveQuotientContinuousPullback F G T i f) a = 0 := by
  let := positiveRationalQuotient_borelSpace F G T i hi I e hc
  have hcompare := properParabolicPositivePeriod_congr_ae F G hPD hG T i hi I e hc P v f
    (Lp.stronglyMeasurable v) f.continuous.stronglyMeasurable hf
  have hperiod : period v =ᵐ[μG₁] period f := hcompare.mono fun _ hg => hg.2
  have hzero : period f =ᵐ[μG₁] 0 := hperiod.symm.trans hv
  have hcont : Continuous (period f) := by
    rw [funext (properParabolicPositivePeriod_eq_constantTerm F G hPD hG T i P f)]
    exact (continuous_normalizedParabolicConstantTerm F G hPD hG P _).comp continuous_subtype_val
  rw [positiveQuotientConstantTerm_normOneProjection F G hPD hG T i hi I e hc]
  exact congrFun (Measure.eq_of_ae_eq hzero hcont continuous_const) _

/-- A compact continuous convolution has a continuous quotient representative with
pointwise zero constant term along the fixed parabolic. -/
def GroupSchemeSingleParabolicL2SmoothingStatement : Prop :=
  have := ‹(Measure.haar : Measure (normOneSubgroup F G)).IsMulRightInvariant›;
  have := ‹(characterRestrict i).range.FiniteIndex›;
  ∀ (k : C_c(A, ℂ)) (v : V), period v =ᵐ[μG₁] 0 →
    ∃ f : C(Q, ℂ), (∀ a, f (LeftCosetSpace.mk Γ a) = positiveQuotientLpSmoothing T i k v a) ∧
      ∀ a, ct (positiveQuotientContinuousPullback F G T i f) a = 0

include hi I e hc in
theorem positiveQuotientLpSmoothing_singleParabolic :
    GroupSchemeSingleParabolicL2SmoothingStatement F G hPD hG T i P := by
  intro k v hv
  obtain ⟨w, hw, hPair, _⟩ := exists_positiveQuotientSmoothingKernel T i hi I e hc k
  let g := positiveQuotientLpSmoothing T i k v
  have hg : Continuous g := by
    have heq : g = fun x => inner ℂ (w x) v := funext fun x => (hPair x v).2.symm
    rw [heq]
    exact hw.inner continuous_const
  let hInv := positiveQuotientLpSmoothing_invariant T i k v
  let f : C(Q, ℂ) := ⟨LeftCosetSpace.lift Γ g hInv, LeftCosetSpace.continuous_lift Γ _ _ hg⟩
  have hk : Integrable (k : A → ℂ) μA := k.continuous.integrable_of_hasCompactSupport k.hasCompactSupport
  refine ⟨f, fun _ => rfl, fun a => ?_⟩
  exact constantTerm_eq_zero_of_properParabolicPositivePeriod_ae_zero F G hPD hG T i hi I e hc P f _
    (positiveQuotientLpSmoothing_ae_eq T i hi I e hc k hk v)
    (properParabolicPositivePeriod_integratedAction_ae_zero F G hPD hG T i hi I e hc P μA k hk v hv) a

end Langlands.Automorphic.GroupSchemeFunctions
