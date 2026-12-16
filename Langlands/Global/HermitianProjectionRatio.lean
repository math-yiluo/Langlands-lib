import Langlands.Global.HermitianFiniteRatio
import Langlands.Global.HermitianCongruenceVolume
import Langlands.Global.HermitianShiftVolume

/-! # Reduction of the line comparison to projected orbit masses -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 3600000
open Langlands.Shimura Module Set

namespace Langlands.Global.WeilSiegel


open MeasureTheory MeasureTheory.Measure
open scoped TensorProduct ENNReal
variable {B : Type} [Ring B] [Algebra ℚ B]
    (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
variable [Module.Finite ℚ B]
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "Xf" => (Bf × Bf × Bf)
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : T2Space Af := t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ

private def finiteCoordinates : Bf ≃ₜ (Fin (finrank ℚ B) → Af) :=
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance : T2Space Bf := (finiteCoordinates (B := B)).symm.t2Space
private local instance : LocallyCompactSpace Bf :=
  (finiteCoordinates (B := B)).isClosedEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Bf :=
  (finiteCoordinates (B := B)).secondCountableTopology
local notation "a₁" => (1 : ℝ) ⊗ₜ[ℚ] (a:B)
local notation "a₂" => (1 : Af) ⊗ₜ[ℚ] (a:B)
local notation "S" => σ.baseChange ℝ
local notation "W" => σ.baseChange Af
private local instance : MeasurableSpace Bfˣ := borel _
private local instance : BorelSpace Bfˣ := ⟨rfl⟩
variable (ha : IsUnit (a:B))
local notation "Uf" => extendedFrameUnitary σ a Af
local notation "q₀" => frameFiniteProjection σ a (0,1,0)
local notation "q₁" => frameFiniteProjection σ a (1,0,0)
variable (ρ : Measure (frameLineGroup (σ.baseChange Af) ((1:Af) ⊗ₜ[ℚ] (a:B))))
local notation "h₁" => ha.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A)
local notation "L₁" => frameLineGroup S (realLevel σ a)
local notation "L₂" => frameLineGroup W ((1:Af) ⊗ₜ[ℚ] (a:B))
private local instance : SecondCountableTopology Bfᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
private local instance : LocallyCompactSpace Bfᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Bfˣ := Units.isEmbedding_embedProduct.secondCountableTopology
private local instance : LocallyCompactSpace Bfˣ := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
private local instance : LocallyCompactSpace (frameSkew W) := (isClosed_frameSkew W).locallyCompactSpace
private local instance : SecondCountableTopology L₂ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : SecondCountableTopology (frameSkew W) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : LocallyCompactSpace L₂ := (isClosed_frameLineGroup W ((1:Af) ⊗ₜ[ℚ] (a:B))).locallyCompactSpace

variable {I : AddSubgroup (Af ⊗[ℚ] B)}
    (h : IsFrameCongruenceLevel (σ.baseChange Af) ((1:Af) ⊗ₜ[ℚ] (a:B)) I)
local notation "C" => frameCongruenceSubgroup h
local notation "c₂" => algebraMap ℚ Af (2:ℚ)⁻¹

/-- On a weighted congruence subgroup the shift factor cancels the regular determinant. -/
theorem frameFiniteRatio_congruence
    (half : ∀ {x y : Bf}, x ∈ I → a₂ * y ∈ I → c₂ • (x * y) ∈ I)
    (dp : Measure Bf) (ds : Measure (frameSkew W))
    [dp.IsAddHaarMeasure] [ds.IsAddHaarMeasure] (ν : rationalLevels σ → Measure Xf) :
    frameFiniteRatio σ a ha ρ dp ds ν C =
    (ρ (frameLineCongruence h)).toReal * ((dp I).toReal * (ds {s | s.val ∈ I}).toReal) *
      ((ν 0 (q₀ '' C)).toReal / (ν a (q₁ '' C)).toReal) := by
  have hc : c₂ + c₂ = 1 := by rw [← map_add, show (2:ℚ)⁻¹ + (2:ℚ)⁻¹ = 1 by norm_num, map_one]
  have hu : IsUnit (a₂) := ha.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] Bf)
  have hm := frameCongruenceSubgroup_null_mass h hu c₂ hc half ρ dp ds
  have hp : dp {x | a₂ * x ∈ I} =
      ENNReal.ofReal |LinearMap.det (LinearMap.mulLeft ℝ (a₁))| * dp I :=
    finite_frameShift_volume (a:B) ha dp I
  have hd : |LinearMap.det (LinearMap.mulLeft ℝ (a₁))| ≠ 0 :=
    abs_ne_zero.mpr (det_frameMultiplier_ne_zero (h₁).unit)
  unfold frameFiniteRatio finiteFrameNullChart
  rw [hm,hp,ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg _)]
  unfold realLevel
  conv_rhs => rw [← mul_div_assoc, ← mul_div_mul_left _ _ hd]
  congr 1
  ring

variable [IsSimpleRing B]

/-- The ratio of the two projected masses in a normalized frame family. -/
def HasFrameProjectionRatio (x : ℝ) : Prop :=
  ∃ (r d : ℕ) (c : Basis (Fin r) ℚ (rationalLevels σ)) (b : Basis (Fin d) ℚ (B × B × B))
    (dx : Measure A) (dw : Measure σ.realSkew) (dy : Measure Aˣ)
    (ν : rationalLevels σ → Measure Xf),
    dx.IsAddHaarMeasure ∧ dw.IsAddHaarMeasure ∧ dy.IsHaarMeasure ∧
    IsNormalizedFrameFamily σ a c b dx dw dy ν ∧
    (ν 0 (q₀ '' C)).toReal / (ν a (q₁ '' C)).toReal = x


variable {σ a h} {x : ℝ}

theorem HasFrameProjectionRatio.finiteRatio (hx : HasFrameProjectionRatio σ a h x)
    (h0 : x ≠ 0) (hc : IsCompact (I : Set Bf)) (ho : IsOpen (I : Set Bf))
    (half : ∀ {x y : Bf}, x ∈ I → a₂ * y ∈ I → c₂ • (x * y) ∈ I)
    (dp : Measure Bf) (ds : Measure (frameSkew W)) [dp.IsAddHaarMeasure] [ds.IsAddHaarMeasure]
    (t : rationalLevels σ) (ht : IsUnit (t:B)) (htI : IsFrameCongruenceLevel W ((1:Af) ⊗ₜ[ℚ] (t:B)) I) :
    HasFiniteFrameRatio σ a ha ρ dp ds t ht
      {g | g.val.2 ∈ frameCongruenceSubgroup htI}
      ((ρ (frameLineCongruence h)).toReal * ((dp I).toReal * (ds {s | s.val ∈ I}).toReal) * x) := by
  obtain ⟨r,d,c,b,dx,dw,dy,ν,hdx,hdw,hdy,hn,he⟩ := hx
  have hu : IsUnit (a₂) := ha.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] Bf)
  refine ⟨r,d,c,b,dx,dw,dy,ν,C,hdx,hdw,hdy,hn,isCompact_frameCongruenceSubgroup h hu hc ho,?_,?_,?_⟩
  · intro hz
    exact h0 (by rw [← he,hz,div_zero])
  · ext g
    exact frameCongruenceSubgroup_plane (ht.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] Bf))
      h htI (framePlaneInclusion σ a t ht g).2 g.val.2 rfl
      ((mem_frameStabilizer_coeff σ t g.val).mp g.property).2
  · rw [frameFiniteRatio_congruence σ a ha ρ h half, he]

variable {ha ρ} [ρ.IsHaarMeasure] {τ : AlgebraInvolution ℚ B} {m : ℕ}
    {a' : rationalLevels σ} {ha' : IsUnit (a':B)}
    {ρ' : Measure (frameLineGroup (σ.baseChange Af) ((1:Af) ⊗ₜ[ℚ] (a':B)))}
    [ρ'.IsHaarMeasure] {τ' : AlgebraInvolution ℚ B}
    {h' : IsFrameCongruenceLevel (σ.baseChange Af) ((1:Af) ⊗ₜ[ℚ] (a':B)) I}
local notation "h₂" => ha'.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A)
local notation "L₁'" => frameLineGroup S (realLevel σ a')

/-- Matching projected ratios and line subgroup masses at the same additive
level give equal covolumes for the line groups with the indicated real densities. -/
theorem HasFrameProjectionRatio.line_mass_eq (hpa : HasFrameProjectionRatio σ a h x)
    (hpb : HasFrameProjectionRatio σ a' h' x) (hx : x ≠ 0)
    (hc : IsCompact (I : Set Bf)) (ho : IsOpen (I : Set Bf))
    (half : ∀ {x y : Bf}, x ∈ I → a₂ * y ∈ I → c₂ • (x * y) ∈ I)
    (half' : ∀ {x y : Bf}, x ∈ I → ((1:Af) ⊗ₜ[ℚ] (a':B)) * y ∈ I → c₂ • (x * y) ∈ I)
    (hm : ρ (frameLineCongruence h) = ρ' (frameLineCongruence h'))
    (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    (tw : IsFrameLineTwist σ a τ) (tw' : IsFrameLineTwist σ a' τ') (β : Basis (Fin m) ℝ σ.realSkew) :
    ∃ (μ : Measure L₁) (μ' : Measure L₁'), μ.IsHaarMeasure ∧ μ'.IsHaarMeasure ∧
      (tw.lie h₁).HasExponentialDensity μ τ.realSkewTraceForm
        (Real.sqrt |(τ.realSkewTraceForm.toMatrix (tw.lineBasis h₁ β)).det|)⁻¹ ∧
      (tw'.lie h₂).HasExponentialDensity μ' τ'.realSkewTraceForm
        (Real.sqrt |(τ'.realSkewTraceForm.toMatrix (tw'.lineBasis h₂ β)).det|)⁻¹ ∧
      (μ.prod ρ) (frameLineDomain σ a) = (μ'.prod ρ') (frameLineDomain σ a') := by
  let dp : Measure Bf := Measure.addHaar
  let ds : Measure (frameSkew W) := Measure.addHaar
  have : dp.IsAddHaarMeasure := by unfold dp; infer_instance
  have : ds.IsAddHaarMeasure := by unfold ds; infer_instance
  have hfa := hpa.finiteRatio ha ρ hx hc ho half dp ds a ha h
  have hfb := hpb.finiteRatio ha' ρ' hx hc ho half' dp ds a ha h
  rw [← hm] at hfb
  apply hfa.line_mass_eq hfb _ hσ hdiv tw tw' β
  have hu : IsUnit (a₂) := ha.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] Bf)
  have hL := isCompact_frameLineCongruence h hu hc ho
  have hK := (isClosed_frameSkew W).isClosedEmbedding_subtypeVal.isCompact_preimage hc
  have hKo : IsOpen {s : frameSkew W | s.val ∈ I} := ho.preimage continuous_subtype_val
  refine mul_ne_zero (mul_ne_zero ?_ (mul_ne_zero ?_ ?_)) hx
  · exact (ENNReal.toReal_pos ((isOpen_frameLineCongruence h ho).measure_ne_zero ρ
      ⟨1,(frameLineCongruence h).one_mem⟩) hL.measure_lt_top.ne).ne'
  · exact (ENNReal.toReal_pos (ho.measure_ne_zero dp ⟨0,I.zero_mem⟩) hc.measure_lt_top.ne).ne'
  · exact (ENNReal.toReal_pos (hKo.measure_ne_zero ds ⟨0,I.zero_mem⟩) hK.measure_lt_top.ne).ne'

end Langlands.Global.WeilSiegel
