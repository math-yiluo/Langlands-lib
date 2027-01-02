import Langlands.Covering.KazhdanPatterson.KPTraceDegreeOneMatchedPowers
import Langlands.Covering.KazhdanPatterson.KPTensorWordComparison
import Langlands.Covering.KazhdanPatterson.KPArchTensorSpace

/-! # Archimedean section matching in degree one -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson
open Global KTheory ArchimedeanGL kpTraceCentreCoordinates
open Langlands.TraceFormula Langlands.TraceFormula.ArchimedeanUnitary
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical CompactlySupported
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
local notation "I" => NumberField.InfinitePlace K
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "G∞" => InfiniteAdelicGL K (r+1)
local notation "T" => SmoothCompactKernel K (r+1)

/-- Regard factors of an infinite tensor as a family indexed by all places.
Finite entries are unused by the infinite slice condition. -/
def kpSectionArchFamily (f : ∀ v : I, C_c(GeneralLinear (r+1) v.Completion, ℂ)) :
    ∀ w : V, (L) w → ℂ
  | .inl _ => fun _ => 0
  | .inr v => f v

theorem kpSectionArchFamily_prod (f : ∀ v : I, C_c(GeneralLinear (r+1) v.Completion, ℂ))
    (x : G∞) : archimedeanTensorTest K (r+1) f x =
      ∏ v : I, kpSectionArchFamily f (.inr v) (Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval v) x) := by
  apply Finset.prod_congr rfl
  intro v _
  rfl

theorem kpPowerNormalizedKernel_one (g : T) : kpPowerNormalizedKernel 1 g = g := by
  simp [kpPowerNormalizedKernel, kpInfinitePowerScale]

namespace KPTraceCoverData
variable {hζ : (primitiveRoots 1 K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (hr : 0 < r) (h1 : KPMezoAssumptionOne 1 (r+1) c)
local notation "D" => C.datum
local notation "π" => fun w => projection ((D).localCocycle w)

/-- Local matching survives every paired translation by the split centre. -/
theorem degreeOne_infiniteSlices (f : ∀ w : V, (L) w → ℂ) :
    KPSectionInfiniteSlices C f (fun w => f w ∘ (π) w) := by
  intro x _ t v
  have he : kpSectionCoverSlice C (.inr v) t (f (.inr v) ∘ (π) (.inr v)) =
      kpSectionLinearSlice (.inr v) t (f (.inr v)) ∘ (π) (.inr v) := by
    funext y
    simp only [kpSectionCoverSlice, Function.comp_apply, map_mul, projection_kpNthPowerLift,
      pow_one, kpSectionLinearSlice]
  rw [he]
  exact C.degreeOne_placeMatch x v _

/-- On the chosen infinite lift, a tensor pulled back along the local projections
has the original product of values. -/
theorem degreeOne_archTensor (f : ∀ w : V, (L) w → ℂ) (x : G∞) :
    kpArchTensor D C.ε.val⁻¹ (fun v => f (.inr v) ∘ (π) (.inr v)) (C.traceArchLift hr h1 x) =
      ∏ v : I, f (.inr v) (Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval v) x) := by
  rw [kpArchTensor, rootsOfUnity_one_eq_one (C.traceArchLift hr h1 x).val.left, map_one, Units.val_one, one_mul]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [Function.comp_apply, NormalizedTwoCocycle.Extension.projection_sectionMap,
    ← kpAdelicGLEval_ofInfinite_inr, ← C.projection_traceInfiniteMap hr h1,
    kpAdelicGLEval_kpNumberFieldAdelicProjection]
  rfl

/-- In degree one the same pure kernel can be used on both sides. -/
theorem degreeOne_sectionKernelPair {g : T} (hg : KPArchPureKernel g) :
    C.SectionKernelPair hr h1 g g := by
  obtain ⟨f,hf⟩ := hg
  let a := kpSectionArchFamily f
  refine ⟨a, fun w => a w ∘ (π) w, C.degreeOne_infiniteSlices a, ?_,
    fun x => (hf x).trans (kpSectionArchFamily_prod f x), fun x => ?_⟩
  · intro v z y
    rw [rootsOfUnity_one_eq_one z, map_one, one_mul, map_one, Units.val_one, one_mul]
  · rw [C.degreeOne_archTensor, hf, kpSectionArchFamily_prod f x]

end KPTraceCoverData
end Langlands.KazhdanPatterson
