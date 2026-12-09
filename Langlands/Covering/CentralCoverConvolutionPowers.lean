import Langlands.Analysis.ConvolutionIntegral
import Langlands.Covering.CentralCoverRightConvolutionDifferentiation

/-! # The test-kernel convolution action on a finite central covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter MeasureTheory Set Topology
open scoped Classical CategoryTheory.MonObj Pointwise

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "μ" => coverHaarMeasure hπ

theorem coverConvolutionIntegral_eq_rightConvolution (h k : E → ℂ) :
    Hecke.convolutionIntegral μ h k = coverRightConvolution hπ (fun g => k g⁻¹) h := by
  funext x
  rw [coverRightConvolution_eq_integral]
  simp [Hecke.convolutionIntegral, mul_inv_rev]

/-- Composition of two right convolutions equals convolution by the left-Haar product
of the two kernels. -/
theorem coverRightConvolution_convolutionIntegral {h k f : E → ℂ}
    (hh : Continuous h) (hc : HasCompactSupport h)
    (hk : Continuous k) (hkc : HasCompactSupport k) (hf : Continuous f) (x : E) :
    coverRightConvolution hπ (Hecke.convolutionIntegral μ h k) f x =
      coverRightConvolution hπ h (coverRightConvolution hπ k f) x := by
  let := hπ.t2Space
  let := hπ.locallyCompactSpace
  let := isHaarMeasure_coverHaarMeasure hπ
  let integrand (z y : E) := (h y * k (y⁻¹ * z)) * f (x * z)
  have hcont : Continuous (Function.uncurry integrand) :=
    ((hh.comp continuous_snd).mul (hk.comp (continuous_snd.inv.mul continuous_fst))).mul
      (hf.comp (continuous_const.mul continuous_fst))
  have hcompact : HasCompactSupport (Function.uncurry integrand) := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((hc.isCompact.mul hkc.isCompact).prod hc.isCompact) ?_
    rintro ⟨z, y⟩ hz
    change (h y * k (y⁻¹ * z)) * f (x * z) ≠ 0 at hz
    obtain ⟨hy, hyz⟩ := mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hz).1
    have hy' : y ∈ tsupport h := subset_tsupport _ hy
    have hyz' : y⁻¹ * z ∈ tsupport k := subset_tsupport _ hyz
    exact ⟨⟨y, hy', y⁻¹ * z, hyz', by simp⟩, hy'⟩
  calc
    _ = ∫ z, (∫ y, integrand z y ∂μ) ∂μ := by
      simp only [coverRightConvolution, Hecke.convolutionIntegral, integrand, integral_mul_const]
    _ = ∫ y, (∫ z, integrand z y ∂μ) ∂μ :=
      integral_integral_swap_of_hasCompactSupport hcont hcompact
    _ = _ := by
      unfold coverRightConvolution
      congr 1 with y
      rw [← integral_mul_left_eq_self («μ» := μ) (fun z => integrand z y) y]
      simp only [integrand, inv_mul_cancel_left, mul_assoc, integral_const_mul]

/-- Translating the convolution output on the right translates the kernel on the left. -/
theorem coverRightConvolution_mul_right (h f : E → ℂ) (x k : E) :
    coverRightConvolution hπ h f (x * k) =
      coverRightConvolution hπ (fun g => h (k⁻¹ * g)) f x := by
  let := hπ.locallyCompactSpace
  let := isHaarMeasure_coverHaarMeasure hπ
  unfold coverRightConvolution
  rw [← integral_mul_left_eq_self (fun g => h (k⁻¹ * g) * f (x * g)) k]
  simp only [inv_mul_cancel_left, mul_assoc]

/-- Left compact-type finiteness of the kernel gives right compact-type finiteness
of its convolution with any continuous function. -/
theorem isInfiniteSubgroupFinite_coverRightConvolution
    (K : Subgroup (InfiniteAdelicGroupPoints F G)) {h f : E → ℂ}
    (hh : Continuous h) (hc : HasCompactSupport h) (hf : Continuous f)
    (hK : IsInfiniteSubgroupFinite π K (fun g => h g⁻¹)) :
    IsInfiniteSubgroupFinite π K (coverRightConvolution hπ h f) := by
  let K' := infiniteSubgroupPreimage π K
  let S : Set (E → ℂ) := range fun k : K' => fun g => h ((k : E)⁻¹ * g)
  let inv : (E → ℂ) →ₗ[ℂ] (E → ℂ) := LinearMap.funLeft ℂ ℂ (fun g : E => g⁻¹)
  have hS : Submodule.span ℂ S = (Submodule.span ℂ (range fun k : K' =>
      fun g : E => h (g * k)⁻¹)).map inv := by
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1
    refine congrArg Set.range (funext fun k => funext fun g => ?_)
    simp [inv, LinearMap.funLeft_apply, mul_inv_rev]
  have hdim : FiniteDimensional ℂ (Submodule.span ℂ S) := by
    rw [hS]
    change FiniteDimensional ℂ (Submodule.span ℂ _) at hK
    infer_instance
  have hcs (ψ : E → ℂ) (hψ : ψ ∈ Submodule.span ℂ S) : Continuous ψ ∧ HasCompactSupport ψ := by
    induction hψ using Submodule.span_induction with
    | mem ψ hψ =>
      obtain ⟨k, rfl⟩ := hψ
      exact ⟨hh.comp (continuous_const.mul continuous_id), hc.comp_homeomorph (Homeomorph.mulLeft _)⟩
    | zero => exact ⟨continuous_const, HasCompactSupport.zero⟩
    | add ψ χ _ _ hψ hχ => exact ⟨hψ.1.add hχ.1, hψ.2.add hχ.2⟩
    | smul c ψ _ hψ => exact ⟨continuous_const.mul hψ.1, hψ.2.smul_left⟩
  let := hπ.locallyCompactSpace
  let := isHaarMeasure_coverHaarMeasure hπ
  have hint (ψ : Submodule.span ℂ S) (x : E) :
      Integrable (fun g => (ψ : E → ℂ) g * f (x * g)) μ :=
    coverRightConvolution_integrable hπ (hcs _ ψ.property).1 (hcs _ ψ.property).2 hf.locallyIntegrable x
  let A : Submodule.span ℂ S →ₗ[ℂ] (E → ℂ) :=
    { toFun := fun ψ => coverRightConvolution hπ ψ.val f
      map_add' := fun ψ χ => funext fun x => by
        simp only [coverRightConvolution, Submodule.coe_add, Pi.add_apply, add_mul]
        exact integral_add (hint ψ x) (hint χ x)
      map_smul' := fun c ψ => funext fun x => by
        simp only [coverRightConvolution, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul,
          RingHom.id_apply, mul_assoc]
        exact integral_const_mul c _ }
  change FiniteDimensional ℂ (Submodule.span ℂ _)
  refine Submodule.finiteDimensional_of_le (Submodule.span_le.2 ?_ : _ ≤ LinearMap.range A)
  rintro _ ⟨k, rfl⟩
  exact ⟨⟨_, Submodule.subset_span ⟨k, rfl⟩⟩, funext fun x =>
    (coverRightConvolution_mul_right hπ h f x k).symm⟩

include hsmooth hcalc in
/-- Covering test functions are closed under their left-Haar convolution product. -/
theorem isCoverTestFunction_convolutionIntegral {h k : E → ℂ}
    (hh : IsCoverTestFunction π h) (hk : IsCoverTestFunction π k) :
    IsCoverTestFunction π (Hecke.convolutionIntegral μ h k) := by
  let := hπ.t2Space
  let := hπ.locallyCompactSpace
  let := isHaarMeasure_coverHaarMeasure hπ
  have hconv := (coverRightConvolutionDifferentiation d hsmooth hcalc hπ
    (coverTestFunction_inv hsmooth hπ hk) hh.1.1.locallyIntegrable).2.1
  obtain ⟨L, hL, hinv⟩ := hh.2.2
  refine ⟨(coverConvolutionIntegral_eq_rightConvolution hπ h k).symm ▸ hconv, ?_, L, hL, ?_⟩
  · refine HasCompactSupport.of_support_subset_isCompact (hh.2.1.isCompact.mul hk.2.1.isCompact) ?_
    intro x hx
    by_contra hout
    apply hx
    apply integral_eq_zero_of_ae
    exact Eventually.of_forall fun y => by
      by_contra hne
      obtain ⟨hy, hyx⟩ := mul_ne_zero_iff.mp hne
      exact hout ⟨y, subset_tsupport _ hy, y⁻¹ * x, subset_tsupport _ hyx, by simp⟩
  · intro l hl x
    rw [coverConvolutionIntegral_eq_rightConvolution]
    simp only [coverRightConvolution, mul_assoc, hinv l hl]

/-- The action of a covering test kernel on continuous functions. -/
def coverRightConvolutionEnd {h : E → ℂ} (hh : IsCoverTestFunction π h) : Module.End ℂ C(E, ℂ) := by
  let := hπ.locallyCompactSpace
  let := isHaarMeasure_coverHaarMeasure hπ
  let hcont (f : C(E, ℂ)) :=
    (coverRightConvolutionDifferentiation d hsmooth hcalc hπ hh f.continuous.locallyIntegrable).2.1.1
  refine { toFun := fun f => ⟨coverRightConvolution hπ h f, hcont f⟩, map_add' := ?_, map_smul' := ?_ }
  · intro f g
    ext x
    change (∫ y, h y * (f (x * y) + g (x * y)) ∂μ) =
      (∫ y, h y * f (x * y) ∂μ) + (∫ y, h y * g (x * y) ∂μ)
    simp only [mul_add]
    exact integral_add
      (coverRightConvolution_integrable hπ hh.1.1 hh.2.1 f.continuous.locallyIntegrable x)
      (coverRightConvolution_integrable hπ hh.1.1 hh.2.1 g.continuous.locallyIntegrable x)
  · intro c f
    ext x
    change (∫ y, h y * (c * f (x * y)) ∂μ) = c * ∫ y, h y * f (x * y) ∂μ
    simp only [mul_left_comm (h _) c, integral_const_mul]

@[simp]
theorem coverRightConvolutionEnd_apply {h : E → ℂ} (hh : IsCoverTestFunction π h) (f : C(E, ℂ)) (x : E) :
    coverRightConvolutionEnd hπ hsmooth hcalc hh f x = coverRightConvolution hπ h f x :=
  rfl

/-- `coverPositiveConvolutionPower h j` has exponent `j + 1`. -/
def coverPositiveConvolutionPower (h : E → ℂ) : ℕ → E → ℂ
  | 0 => h
  | j + 1 => Hecke.convolutionIntegral μ h (coverPositiveConvolutionPower h j)

/-- Positive convolution powers of a covering test kernel act by the corresponding
powers of its right-convolution endomorphism. -/
def CoverConvolutionPowersStatement : Prop :=
  ∀ (h : E → ℂ) (hh : IsCoverTestFunction π h) (j : ℕ),
    IsCoverTestFunction π (coverPositiveConvolutionPower hπ h j) ∧
      ∀ (f : C(E, ℂ)) (x : E),
        coverRightConvolution hπ (coverPositiveConvolutionPower hπ h j) f x =
          ((coverRightConvolutionEnd hπ hsmooth hcalc hh ^ (j + 1)) f) x

theorem coverConvolutionPowers :
    CoverConvolutionPowersStatement hπ hsmooth hcalc := by
  intro h hh j
  induction j with
  | zero => exact ⟨hh, fun f x => by simp [coverPositiveConvolutionPower]⟩
  | succ j ih =>
    refine ⟨isCoverTestFunction_convolutionIntegral hπ hsmooth hcalc hh ih.1, fun f x => ?_⟩
    simp only [coverPositiveConvolutionPower, pow_succ' _ (j + 1), Module.End.mul_apply,
      coverRightConvolutionEnd_apply]
    rw [coverRightConvolution_convolutionIntegral hπ hh.1.1 hh.2.1 ih.1.1.1 ih.1.2.1 f.continuous]
    rw [show coverRightConvolution hπ (coverPositiveConvolutionPower hπ h j) f =
      ((coverRightConvolutionEnd hπ hsmooth hcalc hh ^ (j + 1)) f : E → ℂ) from funext (ih.2 f)]

include hsmooth hcalc in
/-- Both left and right compact-type finiteness are preserved by positive convolution powers. -/
theorem isInfiniteSubgroupFinite_coverPositiveConvolutionPower
    (K : Subgroup (InfiniteAdelicGroupPoints F G)) {h : E → ℂ} (hh : IsCoverTestFunction π h)
    (hR : IsInfiniteSubgroupFinite π K h) (hL : IsInfiniteSubgroupFinite π K (fun x => h x⁻¹))
    (j : ℕ) :
    IsInfiniteSubgroupFinite π K (coverPositiveConvolutionPower hπ h j) ∧
      IsInfiniteSubgroupFinite π K (fun x => coverPositiveConvolutionPower hπ h j x⁻¹) := by
  induction j with
  | zero => exact ⟨hR, hL⟩
  | succ j ih =>
    let k := coverPositiveConvolutionPower hπ h j
    have hk : IsCoverTestFunction π k := (coverConvolutionPowers hπ hsmooth hcalc h hh j).1
    constructor
    · change IsInfiniteSubgroupFinite π K (Hecke.convolutionIntegral μ h k)
      rw [coverConvolutionIntegral_eq_rightConvolution]
      exact isInfiniteSubgroupFinite_coverRightConvolution hπ K (hk.1.1.comp continuous_inv)
        (hk.2.1.comp_homeomorph (Homeomorph.inv E)) hh.1.1 (by simpa only [inv_inv] using ih.1)
    · have heq : (fun x => coverPositiveConvolutionPower hπ h (j + 1) x⁻¹) =
          coverRightConvolution hπ h (fun x => k x⁻¹) := by
        funext x
        simp only [coverPositiveConvolutionPower, Hecke.convolutionIntegral, coverRightConvolution,
          mul_inv_rev, k]
      rw [heq]
      exact isInfiniteSubgroupFinite_coverRightConvolution hπ K hh.1.1 hh.2.1
        (hk.1.1.comp continuous_inv) hL

end Langlands.Covering.CentralCover
