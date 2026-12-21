import Langlands.Covering.KazhdanPatterson.KPTraceCentralAverages
import Langlands.Representation.Hecke.TestFunction

/-! # Moving test functions within central orbits of a finite quotient -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory HarmonicAnalysis Hecke
open scoped Classical

variable {E A : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [T2Space E]
    [Group A] [Fintype A] (d : E →* A) (hd : IsLocallyConstant d)
    (ω : Subgroup.center E →* ℂˣ) (f : SchwartzBruhat E)
local notation "Z" => Subgroup.center E

private def classRepresentative (a : A) : Z :=
  if h : ∃ z : Z, d z.val = a then h.choose else 1

private def classPart (a : A) : SchwartzBruhat E :=
  ⟨fun x => if d x = a then f x else 0,
    hd.comp₂ f.locallyConstant (fun t y => if t = a then y else 0), by
    refine HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport.isCompact ?_
    intro x hx
    apply subset_closure
    change f x ≠ 0
    intro he
    exact hx (by simp [he])⟩

private def shiftedPart (a : A) : SchwartzBruhat E :=
  (ω (classRepresentative d a) : ℂ) • TestFunction.leftTranslate
    (classRepresentative d a).val⁻¹ (classPart d hd f a)

/-- Translate each class in the image of the centre to the identity class,
compensating by the prescribed character. Other classes stay in place. -/
def kpCentralClassTest : SchwartzBruhat E := ∑ a, shiftedPart d hd ω f a

namespace kpCentralClassTest

omit [T2Space E] [Fintype A] in
private theorem shifted_apply (a : A) (x : E) :
    shiftedPart d hd ω f a x = (ω (classRepresentative d a) : ℂ) *
      classPart d hd f a ((classRepresentative d a).val * x) := by
  simp only [shiftedPart,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul,
    TestFunction.leftTranslate_apply,inv_inv]

omit [T2Space E] in
private theorem parts_sum : ∑ a, classPart d hd f a = f := by
  ext x
  simp [Finset.sum_apply,classPart]

omit [T2Space E] in
/-- Over the identity class, central translates of the new test vanish unless
the translating element itself has trivial image. -/
theorem supported {x : E} (hx : d x = 1) (z : Z) (hz : d z.val ≠ 1) :
    kpCentralClassTest d hd ω f (z.val * x) = 0 := by
  simp only [kpCentralClassTest,Submodule.coe_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro a _
  rw [shifted_apply]
  have hne : d ((classRepresentative d a).val * (z.val * x)) ≠ a := by
    intro h
    rw [map_mul,map_mul,hx,mul_one] at h
    have hrep : ∃ t : Z, d t.val = a := ⟨classRepresentative d a * z, by
      rw [Subgroup.coe_mul,map_mul,h]⟩
    have he : d (classRepresentative d a).val = a := by
      rw [classRepresentative,dite_eq_left hrep]
      exact hrep.choose_spec
    rw [he,mul_eq_left] at h
    exact hz h
  simp only [classPart,ite_eq_right hne,mul_zero]

section Average
variable [MeasurableSpace (Subgroup.center E)] [BorelSpace (Subgroup.center E)]
    (μ : Measure (Subgroup.center E)) [μ.IsHaarMeasure] (hω : Continuous ω)

include hω in
omit [Group A] in
private theorem average_sum (u : A → SchwartzBruhat E) (x : E) :
    centerAverage μ ω (∑ a, u a : SchwartzBruhat E) x = ∑ a, centerAverage μ ω (u a) x := by
  have hZ : IsClosed (Z : Set E) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have hi : _root_.Topology.IsClosedEmbedding (fun z : Z => z.val * x) :=
    (Homeomorph.mulRight x).isClosedEmbedding.comp hZ.isClosedEmbedding_subtypeVal
  simp only [centerAverage,Submodule.coe_sum,Finset.sum_apply,Finset.sum_mul]
  refine integral_finsetSum _ (fun a _ => ?_)
  exact (((u a).continuous.comp hi.continuous).mul (Units.continuous_val.comp hω)).integrable_of_hasCompactSupport
    ((u a).hasCompactSupport.comp_isClosedEmbedding hi).mul_right

omit [T2Space E] [Fintype A] in
private theorem average_shifted (a : A) (x : E) :
    centerAverage μ ω (shiftedPart d hd ω f a) x = centerAverage μ ω (classPart d hd f a) x := by
  let z := classRepresentative d a
  unfold centerAverage
  rw [← integral_mul_left_eq_self (μ := μ) (fun w : Z => classPart d hd f a (w.val * x) * (ω w : ℂ)) z]
  refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
  dsimp only
  rw [shifted_apply, Subgroup.coe_mul, mul_assoc z.val, map_mul, Units.val_mul]
  dsimp [z]
  ring

include hω in
/-- The central average in the prescribed character is unchanged everywhere. -/
theorem average : centerAverage μ ω (kpCentralClassTest d hd ω f) = centerAverage μ ω f := by
  funext x
  rw [kpCentralClassTest, average_sum ω μ hω]
  simp_rw [average_shifted]
  rw [← average_sum ω μ hω,parts_sum]

include hω in
/-- On the kernel of `d`, every character agreeing on the central part of that
kernel gives the same average as the original test in the prescribed character. -/
theorem average_on_kernel (η : Z →* ℂˣ) (hη : ∀ z : Z, d z.val = 1 → η z = ω z)
    {x : E} (hx : d x = 1) :
    centerAverage μ η (kpCentralClassTest d hd ω f) x = centerAverage μ ω f x := by
  rw [← average d hd ω f μ hω]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  dsimp only
  by_cases hz : d z.val = 1
  · rw [hη z hz]
  · rw [supported d hd ω f hx z hz,zero_mul,zero_mul]
end Average

omit [T2Space E] in
/-- Vanishing of all two-sided translates integrated along a closed subgroup
of the kernel is preserved. -/
theorem constant_term {N : Subgroup E} [MeasurableSpace N] [BorelSpace N]
    (hN : IsClosed (N : Set E)) (hker : N ≤ d.ker) (ν : Measure N) [ν.IsHaarMeasure]
    (hf : ∀ x y, (∫ u : N, f (x * u.val * y) ∂ν) = 0) (x y : E) :
    (∫ u : N, kpCentralClassTest d hd ω f (x * u.val * y) ∂ν) = 0 := by
  have hi : _root_.Topology.IsClosedEmbedding (fun u : N => x * u.val * y) :=
    ((Homeomorph.mulLeft x).trans (Homeomorph.mulRight y)).isClosedEmbedding.comp
      hN.isClosedEmbedding_subtypeVal
  have hint (a : A) : Integrable (fun u : N => shiftedPart d hd ω f a (x * u.val * y)) ν :=
    ((shiftedPart d hd ω f a).continuous.comp hi.continuous).integrable_of_hasCompactSupport
      ((shiftedPart d hd ω f a).hasCompactSupport.comp_isClosedEmbedding hi)
  simp only [kpCentralClassTest,Submodule.coe_sum,Finset.sum_apply]
  rw [integral_finsetSum _ (fun a _ => hint a)]
  apply Finset.sum_eq_zero
  intro a _
  let z := (classRepresentative d a).val
  have he (u : N) : d (z * (x * u.val * y)) = d (z * x * y) := by
    simp only [map_mul,MonoidHom.mem_ker.mp (hker u.property),one_mul,mul_assoc]
  by_cases h : d (z * x * y) = a
  · dsimp only [z] at he h
    simp only [shifted_apply,classPart,he,ite_eq_left h,integral_const_mul]
    simp only [← mul_assoc,hf,mul_zero]
  · dsimp only [z] at he h
    simp only [shifted_apply,classPart,he,ite_eq_right h,mul_zero,integral_zero]

end kpCentralClassTest
end Langlands.KazhdanPatterson
