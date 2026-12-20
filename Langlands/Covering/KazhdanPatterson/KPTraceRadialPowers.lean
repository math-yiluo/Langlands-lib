import Langlands.Covering.KazhdanPatterson.KPTraceSimplePowers
import Langlands.Covering.KazhdanPatterson.KPTraceUnitaryGelfand
import Langlands.Covering.KazhdanPatterson.KPArchLinearPowers

/-! # Simple ordinary spectrum for matched radial kernels -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.KPArchRadial
open _root_.MeasureTheory _root_.MeasureTheory.Measure Global Automorphic NumberField
open Langlands.TraceFormula ArchimedeanGL ArchimedeanUnitary Langlands.Archimedean
open Langlands.Analysis Langlands.Analysis.OperatorIdeals ComplexPlace
open scoped Classical Matrix.Norms.Operator
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {r : ℕ}
local notation "I" => NumberField.InfinitePlace K

/-- Simultaneous complex matrix coordinates at all infinite places. -/
def complexCoordinates (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] (r : ℕ) :
    InfiniteAdelicGL K r ≃ₜ* (NumberField.InfinitePlace K → GeneralLinear r ℂ) :=
  let e := fun v : NumberField.InfinitePlace K => linearModel (IsTotallyComplex.isComplex v) r
  (infiniteCoordinates K r).trans {
    toFun := fun x v => e v (x v)
    invFun := fun y v => (e v).symm (y v)
    left_inv := fun x => funext fun v => (e v).symm_apply_apply (x v)
    right_inv := fun y => funext fun v => (e v).apply_symm_apply (y v)
    map_mul' := fun x y => funext fun v => map_mul (e v) (x v) (y v)
    continuous_toFun := continuous_pi fun v => (e v).continuous.comp (continuous_apply v)
    continuous_invFun := continuous_pi fun v => (e v).symm.continuous.comp (continuous_apply v) }

section Invariance
variable [MeasurableSpace (GeneralLinear r ℂ)] [BorelSpace (GeneralLinear r ℂ)]
  (μ : Measure (GeneralLinear r ℂ)) [IsHaarMeasure μ] (n : ℕ) [NeZero n]

theorem archLinearPower_invariant (R : I → ℝ) (j : ℕ) (k : InfiniteAdelicGL K r)
    (hk : ∀ v, complexCoordinates K r k v ∈ unitaryCompact ℂ r) (x : InfiniteAdelicGL K r) :
    archLinearPower μ n R j (k*x) = archLinearPower μ n R j x ∧
    archLinearPower μ n R j (x*k) = archLinearPower μ n R j x := by
  let F := fun v : I => compactlySupportedMulConvolutionPowers μ (radialSource r (NeZero.pos n) (R v)) j
  have hb (v : I) : BiUnitary (F v) := BiUnitary.powers μ (biUnitary_radialSource r (NeZero.pos n) (R v)) j
  have he (y : InfiniteAdelicGL K r) : archLinearPower μ n R j y =
      ∏ v, F v (complexCoordinates K r y v) := rfl
  simp only [he, map_mul, Pi.mul_apply]
  exact ⟨Finset.prod_congr rfl fun v _ => (hb v).2 _ ⟨_,hk v⟩,
    Finset.prod_congr rfl fun v _ => (hb v).1 _ ⟨_,hk v⟩⟩
end Invariance

local notation "G" => InfiniteAdelicGL K (r+1)
local notation "ν" => leftHaarMeasure K (r+1)
private local instance {F : Type} [CommRing F] [TopologicalSpace F] (n : ℕ) :
    MeasurableSpace (GeneralLinear n F) := borel _
private local instance {F : Type} [CommRing F] [TopologicalSpace F] (n : ℕ) :
    BorelSpace (GeneralLinear n F) := ⟨rfl⟩
private local instance : SecondCountableTopology G := infiniteGL_secondCountableTopology K (r+1)

private theorem symmetric_action
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : G →* (H →L[ℂ] H)) (hu : IsIrreducibleUnitaryRepresentation π)
    (T : H →L[ℂ] H) (f : G → ℂ) (hi : Integrable f ν)
    (hb : ∀ k : G, (∀ v, complexCoordinates K (r+1) k v ∈ unitaryCompact ℂ (r+1)) →
      ∀ x, f (k*x) = f x ∧ f (x*k) = f x)
    (ht : ∀ v, T v = ∫ x, f x • π x v ∂ν) : KPTraceSymmetricProducts π T := by
  have : IsInvInvariant ν := kpTraceLinearHaar_inv
  have hn : ∀ y x, ‖π y x‖ = ‖x‖ := fun y x =>
    (LinearMap.norm_map_iff_inner_map_map (π y)).mpr (hu.1.2 y) x
  have hm : ∀ x, AEStronglyMeasurable (fun y => π y x) ν := fun x =>
    (show Continuous (fun y => π y x) from
      hu.1.1.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  exact unitaryGelfand ν (complexCoordinates K (r+1)) π T f hb
    (isometricActionIntegrand_integrable ν π hn hm f hi) ht

variable [CompactSpace (AdeleQuotient K)]

def RadialPowersStatement (K : Type) [Field K] [NumberField K] [IsTotallyComplex K]
    [CompactSpace (AdeleQuotient K)] (r : ℕ) [MeasurableSpace (GeneralLinear (r+1) ℂ)]
    [BorelSpace (GeneralLinear (r+1) ℂ)] (μ : Measure (GeneralLinear (r+1) ℂ))
    [IsHaarMeasure μ] (n : ℕ) [NeZero n] : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ (R : NumberField.InfinitePlace K → ℝ) (g : ℕ → SmoothCompactKernel K (r+1)),
    (∀ j x, (g j).val.val x = archLinearPower μ n R j x) →
    ∀ S : KPLinearIndex K r, kpLinearInfiniteOperator S (g 0) ≠ 0 →
      KPTraceLinearPowers S g a ∧ KPTraceSymmetricProducts (kpLinearInfiniteRepresentation S)
        (kpLinearInfiniteOperator S (g 1))

theorem radialPowers [MeasurableSpace (GeneralLinear (r+1) ℂ)] [BorelSpace (GeneralLinear (r+1) ℂ)]
    (μ : Measure (GeneralLinear (r+1) ℂ)) [IsHaarMeasure μ] (n : ℕ) [NeZero n] :
    RadialPowersStatement K r μ n := by
  obtain ⟨a,ha⟩ := archLinearPower_scaled μ n ν
  refine ⟨a,(ha 0).1,fun R g hg S hS => ?_⟩
  have he : (fun j => (g j).val.val) = archLinearPower μ n R := funext fun j => funext (hg j)
  have hf : IsScaledPowerFamily ν (fun j => (g j).val.val) a := he.symm ▸ ha R
  refine ⟨⟨hf,hS⟩,symmetric_action _ (kpLinearInfiniteRepresentation_irreducible S) _ _
    (hf.integrable 1) ?_ (kpLinearInfiniteOperator_integrated S (g 1))⟩
  intro k hk x
  simpa only [hg] using archLinearPower_invariant μ n R 1 k hk x

end Langlands.KazhdanPatterson.KPArchRadial
