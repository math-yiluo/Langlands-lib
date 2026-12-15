import Langlands.Covering.KazhdanPatterson.KPTraceRestrictedConvolution
import Langlands.Covering.KazhdanPatterson.KPTraceUnitTests
import Langlands.Analysis.FiniteCharacterAverage

/-! # Convolution by local level units -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
namespace Langlands.KazhdanPatterson
open Filter _root_.MeasureTheory Hecke
open NormalizedTwoCocycle.Extension (inl inl_mul_sectionMap sectionMap)
open scoped Classical
attribute [local instance] trivialCoefficientAction

section Local
variable {Y A : Type*} [Group Y] [CommGroup A]
  {L : Subgroup Y} {j : A →* Y} {χ : A →* ℂˣ} {f b : Y → ℂ}

/-- An unnormalized level unit with coefficient character `χ`. -/
def kpTraceLevelUnit (L : Subgroup Y) (j : A →* Y) (χ : A →* ℂˣ) (f : Y → ℂ) : Prop :=
  (∀ a y, f (j a * y) = (χ a : ℂ) * f y) ∧ (∀ k ∈ L, f k = 1) ∧
    ∀ y, f y ≠ 0 → ∃ a, ∃ k ∈ L, y = j a * k

private theorem kernel [Finite A] (hf : kpTraceLevelUnit L j χ f)
    (y : Y) (h : ∀ a, ∀ k ∈ L, b (k⁻¹ * (j a)⁻¹ * y) = (χ a⁻¹ : ℂ) * b y) (x : Y) :
    f x * b (x⁻¹ * y) = (Complex.normSq (f x) : ℂ) * b y := by
  let := Fintype.ofFinite A
  by_cases hx : f x = 0
  · simp [hx]
  obtain ⟨a,k,hk,rfl⟩ := hf.2.2 x hx
  rw [hf.1,hf.2.1 k hk,mul_one,mul_inv_rev,h a k hk,← mul_assoc,← Units.val_mul,
    ← map_mul, mul_inv_cancel,map_one,Units.val_one,Complex.normSq_eq_norm_sq,
    Analysis.norm_finiteCharacter χ a]
  simp

theorem kpTraceLevelUnit.convolution [Finite A] [TopologicalSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (μ : Measure Y) [μ.IsHaarMeasure] (hf : kpTraceLevelUnit L j χ f)
    (hc : Continuous f) (hk : HasCompactSupport f)
    (hb : ∀ a y, b (j a * y) = (χ a : ℂ) * b y) (hl : ∀ k ∈ L, ∀ y, b (k * y) = b y) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ y, convolutionIntegral μ f b y = c * b y := by
  refine ⟨∫ x, (Complex.normSq (f x) : ℂ) ∂μ,?_,fun y => ?_⟩
  · rw [integral_complex_ofReal,Ne,Complex.ofReal_eq_zero]
    exact ((Complex.continuous_normSq.comp hc).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (hk.comp_left (g := Complex.normSq) (by simp)) (fun x => Complex.normSq_nonneg _)
      (x := 1) (by simp [hf.2.1 1 L.one_mem])).ne'
  · rw [convolutionIntegral,← integral_mul_const]
    apply integral_congr_ae (Eventually.of_forall _)
    intro x
    exact kernel hf y (fun a k h => by rw [mul_assoc,hl _ (L.inv_mem h),← map_inv,hb]) x

theorem kpTraceLevelUnit.square [Finite A] (hf : kpTraceLevelUnit L j χ f)
    (hb : kpTraceLevelUnit L j χ b) (hj : ∀ a, j a ∈ Subgroup.center Y)
    (y : Y) (hy : y ∈ L) (x : Y) : f x * b (x⁻¹ * y) = (Complex.normSq (f x) : ℂ) := by
  refine (kernel hf (b := b) y ?_ x).trans (by rw [hb.2.1 y hy,mul_one])
  intro a k hk
  rw [← map_inv,Subgroup.mem_center_iff.mp (hj a⁻¹) k⁻¹,mul_assoc,hb.1,
    hb.2.1 _ (L.mul_mem (L.inv_mem hk) hy),hb.2.1 y hy]

end Local


variable {K : Type} [Field K] [NumberField K] {r n : ℕ}
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "J" => adelicTameLinearLevel O (kpNumberFieldTamePlaces (K := K) n) r
variable {A : Type} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
variable [∀ w, TopologicalSpace (D.localCocycle w).Extension]
  {ε : A →* ℂˣ} {f g : ∀ w : KTheory.NumberFieldPlace K, GeneralLinear r (KTheory.placeCompletion K w) → ℂ}
  {u b : ∀ w : KTheory.NumberFieldPlace K, (D.localCocycle w).Extension → ℂ}

theorem kpTraceTensorFactors.levelUnit (h : kpTraceTensorFactors D ε f u) :
    ∀ᶠ w in cofinite, kpTraceLevelUnit (D.liftedLevel w) (inl (D.localCocycle w)) ε⁻¹ (u w) := by
  obtain ⟨_,_,_,hu,_,_,ht⟩ := h
  filter_upwards [hu.eventually_eq_one,ht] with w hw hs
  refine ⟨hu.genuine w,hw,fun y hy => ⟨y.left,sectionMap (D.localCocycle w) y.right,?_,
    (inl_mul_sectionMap _ y).symm⟩⟩
  exact (D.mem_liftedLevel_iff w _).mpr ⟨rfl,hs y hy⟩

theorem kpTraceTensorFactors.squareTail [Finite A] (h : kpTraceTensorFactors D ε f u)
    (h' : kpTraceTensorFactors D ε g b) :
    kpTraceRestrictedFactors.SquareTail J f g ∧
    kpTraceRestrictedFactors.SquareTail D.liftedLevel u b := by
  constructor
  · unfold kpTraceRestrictedFactors.SquareTail
    filter_upwards [h.2.2.1,h'.2.2.1] with w hw hw' k hk y
    by_cases hy : y ∈ J w
    · simp [hw,hw',hy,(J w).mul_mem ((J w).inv_mem hy) hk]
    · simp [hw,hy]
  · unfold kpTraceRestrictedFactors.SquareTail
    filter_upwards [h.levelUnit D,h'.levelUnit D] with w hw hw'
    exact hw.square hw' (D.localCocycle w).inl_mem_center

end Langlands.KazhdanPatterson
