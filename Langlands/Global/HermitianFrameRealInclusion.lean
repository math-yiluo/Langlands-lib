import Langlands.Global.HermitianFrameTraceLevel
import Langlands.Global.SimilitudeRealSliceHaar

/-! # Restricting the real slice measure to the unitary line -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution Langlands.LinearLieGroup
open Module MeasureTheory Filter Topology Set
open scoped TensorProduct ENNReal NNReal

namespace Langlands.Global.WeilSiegel

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
  {σ τ : AlgebraInvolution ℚ B} {a : rationalLevels σ} {m : ℕ}
local notation "A" => ℝ ⊗[ℚ] B
local notation "inclR" => (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A)
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : CompleteSpace A := FiniteDimensional.complete ℝ _
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
local notation "T" => τ.baseChange ℝ
local notation "L" => frameLineGroup (σ.baseChange ℝ) (realLevel σ a)

namespace IsFrameAdjoint
variable (ht : IsFrameAdjoint σ (a:B) τ)

/-- Regard an isometry of the real line as a slice element of multiplier one. -/
def realInclusion (ht : IsFrameAdjoint σ (a:B) τ) : L →* τ.realSlice :=
  (((T).unitaryInclusion.comp (ht.baseChange ℝ).equiv.toMonoidHom).codRestrict
    τ.realSlice (fun _ => show (1 : ℝˣ)^2 = 1 from one_pow _))

omit [Module.Finite ℚ B] in
theorem mem_range_realInclusion (x : τ.realSlice) :
    x ∈ (realInclusion (a := a) ht).range ↔ Points.multiplier τ ℝ x.val = 1 := by
  constructor
  · rintro ⟨y,rfl⟩
    rfl
  · intro hx
    let y : (T).multiplier.ker := ⟨x.val,hx⟩
    refine ⟨(ht.baseChange ℝ).equiv.symm ((T).unitaryEquivKernel.symm y),Subtype.ext ?_⟩
    change (T).unitaryInclusion ((ht.baseChange ℝ).equiv _) = x.val
    rw [MulEquiv.apply_symm_apply]
    exact congrArg Subtype.val ((T).unitaryEquivKernel.apply_symm_apply y)

theorem isOpenEmbedding_realInclusion : IsOpenEmbedding (realInclusion (a := a) ht) := by
  have hc : Continuous (realInclusion (a := a) ht) := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val.prodMk continuous_const
  have hu : Continuous τ.realSliceUnit := continuous_fst.comp
    (continuous_subtype_val.comp continuous_subtype_val)
  refine ⟨IsEmbedding.of_comp hc hu (show IsEmbedding (Subtype.val : L → Aˣ) from IsEmbedding.subtypeVal),?_⟩
  have he : Set.range (realInclusion (a := a) ht) =
      {x : τ.realSlice | 0 < (Points.multiplier τ ℝ x.val : ℝ)} := by
    ext x
    change x ∈ (realInclusion (a := a) ht).range ↔ _
    rw [ht.mem_range_realInclusion (a := a),Units.ext_iff]
    let c := Points.multiplier τ ℝ x.val
    have hx : c ^ 2 = 1 := x.property
    have hs : (c:ℝ)^2 = 1 := by
      simpa only [Units.val_pow_eq_pow_val,Units.val_one] using congrArg Units.val hx
    change (c:ℝ) = 1 ↔ 0 < (c:ℝ)
    rcases sq_eq_one_iff.mp hs with h|h <;> rw [h] <;> norm_num
  rw [he]
  exact isOpen_lt continuous_const (Units.continuous_val.comp
    ((Points.continuous_multiplier τ ℝ).comp continuous_subtype_val))

theorem haar_realInclusion (μ : Measure τ.realSlice) [μ.IsHaarMeasure] :
    (μ.comap (realInclusion (a := a) ht)).IsHaarMeasure :=
  Measure.IsHaarMeasure.comap (mH := inferInstance) μ (ht.isOpenEmbedding_realInclusion (a := a))

variable [Nontrivial B]
local notation "H" => IsFrameLineTwist.lie (IsFrameAdjoint.lineTwist (a := a) ht) (ht.unit.map inclR)

theorem image_exponentialBox (β : Basis (Fin m) ℝ τ.realSkew) (ε : ℝ) :
    (realInclusion (a := a) ht) '' ((H).exponentialBox β ε) = τ.realSliceExponentialBox β ε := by
  ext x
  constructor
  · rintro ⟨_,⟨t,h,rfl⟩,rfl⟩
    exact ⟨t,h,rfl⟩
  · rintro ⟨t,h,he⟩
    exact ⟨(H).expG (β.equivFun.symm t),⟨t,h,rfl⟩,τ.realSliceUnitsEquiv.injective he⟩

/-- Restriction along the open inclusion preserves the trace density scale. -/
theorem density_realInclusion {μ : Measure τ.realSlice} {c : ℝ}
    (hd : τ.HasSliceTraceDensity μ c) :
    (H).HasExponentialDensity (μ.comap (realInclusion (a := a) ht)) τ.realSkewTraceForm c := by
  intro β
  have hgram : LinearMap.BilinForm.toMatrix β τ.realSkewTraceForm =
      Matrix.of (fun i j => LinearMap.trace ℝ A (LinearMap.mulLeft ℝ ((β i : A) * (β j : A)))) := by
    ext i j
    rw [LinearMap.BilinForm.toMatrix_apply]
    rfl
  rw [hgram]
  refine (hd β).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [measureReal_def,(ht.isOpenEmbedding_realInclusion (a := a)).measurableEmbedding.comap_apply,
    ht.image_exponentialBox (a := a), τ.realSliceExponentialBox_eq β hε]
  rfl

end IsFrameAdjoint
end Langlands.Global.WeilSiegel
