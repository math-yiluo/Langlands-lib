import Langlands.Covering.KazhdanPatterson.KPArchAdelicAssembly
import Langlands.Covering.KazhdanPatterson.KPArchPowerFactors
import Langlands.Covering.KazhdanPatterson.KPTraceUnitTests
import Langlands.Covering.KazhdanPatterson.KPPlaceSplitIntertwiners

/-! # The finite and archimedean factors of adelic trace tests -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option maxRecDepth 6000
open scoped Classical Matrix.Norms.Operator
namespace Langlands.KazhdanPatterson.KPArchRadial
open KTheory NumberField Global Filter kpTraceCentreCoordinates
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open NormalizedTwoCocycle.Extension (inl sectionMap inl_mul_sectionMap)
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
local notation "V" => KTheory.NumberFieldPlace K
local notation "I" => NumberField.InfinitePlace K
local notation "W" => Global.FinitePlace K
local notation "L" => fun w => GeneralLinear r (KTheory.placeCompletion K w)
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) n) r
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n r

/-- Finite linear tensor, depending only on the nonarchimedean inputs. -/
def finiteLinearTensor (l : ∀ v : W, (L) (.inl v) → ℂ) (b : FiniteAdelicGL K r) : ℂ :=
  ∏ᶠ v : W, l v (kpAdelicGLEval r (.inl v) (AdelicGL.ofFinite K r b))

theorem linearTensor_split (f : ∀ w : V, (L) w → ℂ)
    (hf : ∀ᶠ w in cofinite, ∀ y ∈ J w, f w y = 1)
    (a : InfiniteAdelicGL K r) (b : FiniteAdelicGL K r) :
    linearTensor Q f (AdelicGL.pair K r a b) =
      (∏ v : I, f (.inr v) (Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval v) a)) *
        finiteLinearTensor (fun v => f (.inl v)) b := by
  let z := (Q).symm (AdelicGL.pair K r a b)
  have hz : Function.HasFiniteMulSupport fun w => f w (z w) := by
    apply Filter.eventually_cofinite.mp
    filter_upwards [hf,z.eventually] with i h hi
    exact h _ hi
  change (∏ᶠ w, f w (z w)) = _
  rw [KPRankTwoGaussExpansion.finprod_sum_type _ hz,
    finprod_eq_prod_of_fintype (fun v : I => f (.inr v) (z (.inr v))), mul_comm]
  congr 1

section Cover
variable {A : Type} [CommGroup A] (D : RestrictedProductCocycleData
    (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A)
local notation "E" => fun w => (D.localCocycle w).Extension
local notation "B" => kpFiniteAdelicCover D
local notation "T" => kpPureArchimedeanSubgroup D

/-- The finite tensor carries its own coefficient character because the two pure
subgroups of the cover share the coefficient group. -/
def finiteCoverTensor (χ : A →* ℂˣ) (t : ∀ v : W, (E) (.inl v) → ℂ) (b : B) : ℂ :=
  (χ b.val.left : ℂ) * ∏ᶠ v : W, t v (sectionMap (D.localCocycle (.inl v)) (b.val.right (.inl v)))

private def finiteFamily (b : B) : D.RestrictedLocalCovers :=
  ⟨fun v => sectionMap (D.localCocycle v) (b.val.right v),
    b.val.right.eventually.mono fun v hv => (D.mem_liftedLevel_iff v _).mpr ⟨rfl,hv⟩⟩

private theorem finiteFamily_inr (b : B) (v : I) : finiteFamily D b (.inr v) = 1 := by
  have he : b.val.right (.inr v) = 1 := by
    rw [← kpAdelicGLEval_kpNumberFieldAdelicProjection, ← ofFinite_finiteProjection D b,
      ← map_one (kpAdelicGLEval r (.inr v))]
    apply Units.ext
    ext i j
    change AdelicGL.infinite K r (AdelicGL.ofFinite K r (finiteProjection D b)) i j v =
      AdelicGL.infinite K r 1 i j v
    rw [AdelicGL.infinite_ofFinite,map_one]
  exact NormalizedTwoCocycle.Extension.ext rfl he

private theorem finiteFamily_lift (b : B) :
    inl D.cocycle b.val.left * D.coverMap (finiteFamily D b) = b.val := by
  have he : D.coverMap (finiteFamily D b) = sectionMap D.cocycle b.val.right := by
    apply NormalizedTwoCocycle.Extension.ext
    · rw [D.coverMap_left]
      exact finprod_one
    · rfl
  rw [he, inl_mul_sectionMap]

theorem restrictedTensor_split {χ : A →* ℂˣ} (u : ∀ w : V, (E) w → ℂ)
    (hu : D.IsGenuineLocalFactors χ u) (a : T) (b : B) :
    D.restrictedTensor u (a.val * b.val) = kpArchTensor D χ (fun v => u (.inr v)) a *
      finiteCoverTensor D χ (fun v => u (.inl v)) b := by
  obtain ⟨y,rfl⟩ := kpArchAssembly_surjective D a
  let z := kpArchFamily D y * finiteFamily D b
  have he : (kpArchAssembly D y).val * b.val = inl D.cocycle b.val.left * D.coverMap z := by
    unfold z
    rw [map_mul, ← mul_assoc, ← Subgroup.mem_center_iff.mp (D.cocycle.inl_mem_center b.val.left),
      mul_assoc, finiteFamily_lift]
    rfl
  rw [he, hu.restrictedTensor_inl_mul, hu.restrictedTensor_coverMap,
    KPRankTwoGaussExpansion.finprod_sum_type _ (hu.hasFiniteMulSupport z),
    finprod_eq_prod_of_fintype (fun v : I => u (.inr v) (z (.inr v))),
    kpArchTensor_assembly D χ _ (fun v => hu.genuine (.inr v))]
  have hi : (∏ v : I, u (.inr v) (z (.inr v))) = ∏ v : I, u (.inr v) (y v) := by
    apply Finset.prod_congr rfl
    intro v _
    change u (.inr v) (y v * finiteFamily D b (.inr v)) = _
    rw [finiteFamily_inr, mul_one]
  have hf : (∏ᶠ v : W, u (.inl v) (z (.inl v))) =
      ∏ᶠ v : W, u (.inl v) (sectionMap (D.localCocycle (.inl v)) (b.val.right (.inl v))) := by
    apply finprod_congr
    intro v
    change u (.inl v) (1 * finiteFamily D b (.inl v)) = _
    rw [one_mul]
    rfl
  rw [hi,hf,finiteCoverTensor]
  ring
end Cover

namespace HasArchPowerFactors
variable [IsTotallyComplex K] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  {C : KPTraceCoverData hζ r c}
  [MeasurableSpace (GeneralLinear r ℂ)] [BorelSpace (GeneralLinear r ℂ)]
  {μ : Measure (GeneralLinear r ℂ)} [IsHaarMeasure μ] {R : NumberField.InfinitePlace K → ℝ} {j : ℕ}
  {f : ∀ w : KTheory.NumberFieldPlace K, GeneralLinear r (KTheory.placeCompletion K w) → ℂ}
  {u : ∀ w : KTheory.NumberFieldPlace K, (C.datum.localCocycle w).Extension → ℂ}

/-- Both global tests pull back to the prescribed archimedean powers times factors
which depend on the finite inputs alone. -/
theorem adelicTensors (h : HasArchPowerFactors C μ R j f u)
    (ht : letI := C.topology; kpTraceTensorFactors C.datum C.ε.val f u) :
    letI := C.topology
    letI := C.group
    letI := C.datum.adelicTopology
    (∀ a b, kpTraceCentreCoordinates.linearTensor Q f ((linearAssembly K r).hom (a,b)) =
      archLinearPower μ n R j a * finiteLinearTensor (fun v => f (.inl v)) b) ∧
    (∀ a b, C.datum.restrictedTensor u ((coverAssembly C.datum C.levels C.proj).hom (a,b)) =
      archCoverPower C μ R j a * finiteCoverTensor C.datum C.ε.val⁻¹ (fun v => u (.inl v)) b) := by
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  constructor
  · intro a b
    have hf : ∀ᶠ w in cofinite, ∀ y ∈ J w, f w y = 1 :=
      ht.2.2.1.mono fun _ hy y hm => (hy y).trans (ite_eq_left hm)
    rw [linearAssembly_apply, linearTensor_split f hf, h.linearTensor]
  · intro a b
    rw [coverAssembly_apply, restrictedTensor_split C.datum u ht.2.2.2.1, h.coverTensor]
end HasArchPowerFactors
end Langlands.KazhdanPatterson.KPArchRadial
