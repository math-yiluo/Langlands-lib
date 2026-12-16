import Langlands.Global.HermitianNullDiagonal
import Langlands.Global.TriangularProductMeasure

/-! # Real and finite factors of null stabilizer cylinders -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 950000
open Langlands.Shimura Module Set MeasureTheory MeasureTheory.Measure
open scoped TensorProduct ENNReal

namespace Langlands.Global.WeilSiegel
variable {B : Type} [Ring B] [Algebra ℚ B]
    (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
variable [Module.Finite ℚ B]
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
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
local notation "L" => adelicFrameLineGroup σ a
local notation "P" => (A × Bf)
local notation "J" => adelicFrameSkew σ
local notation "N" => adelicFrameNullGroup σ a
local notation "N₁" => frameNullGroup S a₁
local notation "N₂" => frameNullGroup W a₂
local notation "L₂" => frameLineGroup W a₂
variable (ha : IsUnit (a:B))

attribute [local instance] secondCountable_adelicFrameNullGroup borel_adelicFrameNullGroup

/-- Inversion for the adelic triangular measure follows from invariance on
both sides and σ-finiteness in the three coordinates. -/
theorem adelicFrameNullMeasure_invInvariant [IsSimpleRing B] (μ : Measure L) (dp : Measure P) (ds : Measure J)
    [SigmaFinite μ] [SigmaFinite dp] [SigmaFinite ds] [μ.IsMulLeftInvariant]
    [μ.IsMulRightInvariant] [dp.IsAddHaarMeasure] [ds.IsAddLeftInvariant] :
    (adelicFrameNullMeasure σ a ha μ dp ds).IsInvInvariant := by
  obtain ⟨hl,hr,_⟩ := adelicFrameNullMeasure_invariant σ a ha μ dp ds
  have : SigmaFinite (adelicFrameNullMeasure σ a ha μ dp ds) :=
    (adelicFrameNullChart σ a ha).symm.sigmaFinite_map
  exact invInvariant_of_biinvariant _

local notation "h₁" => ha.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A)
private theorem real_half_add : (2:ℝ)⁻¹ + (2:ℝ)⁻¹ = 1 := by norm_num
local notation "R" => frameNullChart S a₁ h₁ (realLevel_symmetric σ a) (2:ℝ)⁻¹ real_half_add

/-- The finite coordinate chart, using the image of the rational half. -/
def finiteFrameNullChart : N₂ ≃ᵐ (L₂ × Bf × frameSkew W) :=
  frameNullChart W a₂ (ha.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] Bf))
    (by rw [AlgebraInvolution.baseChange_tmul,show σ a = a from sub_eq_zero.mp a.property])
    (algebraMap ℚ Af (2:ℚ)⁻¹) (by rw [← map_add,show (2:ℚ)⁻¹ + (2:ℚ)⁻¹ = 1 by norm_num,map_one])

local notation "F" => finiteFrameNullChart σ a ha

theorem adelicFrameNullChart_eq :
    adelicFrameNullChart σ a ha = triangularProductChart R F := by
  unfold adelicFrameNullChart
  have he : algebraMap ℚ ℝ (2:ℚ)⁻¹ = (2:ℝ)⁻¹ := by norm_num
  simp only [he]
  rfl

variable (μ : Measure (frameLineGroup (σ.baseChange ℝ) (realLevel σ a)))
    (dp : Measure (ℝ ⊗[ℚ] B)) (ds : Measure (frameSkew (σ.baseChange ℝ)))
    (μ' : Measure (frameLineGroup (σ.baseChange Af) (finiteLevel σ a)))
    (dp' : Measure (Af ⊗[ℚ] B)) (ds' : Measure (frameSkew (σ.baseChange Af)))
    [SigmaFinite μ] [SigmaFinite dp] [SigmaFinite ds]
    [SigmaFinite μ'] [SigmaFinite dp'] [SigmaFinite ds']
local notation "κ" => adelicFrameNullMeasure σ a ha (μ.prod μ') (dp.prod dp') (ds.prod ds')
local notation "κ₁" => triangularGroupMeasure R μ dp ds
local notation "κ₂" => triangularGroupMeasure F μ' dp' ds'

theorem adelicFrameNullMeasure_prod : κ = (κ₁).prod κ₂ := by
  rw [adelicFrameNullMeasure,adelicFrameNullChart_eq,triangularGroupMeasure_prod]

local notation "k" => frameNullInclusion σ a
local notation "U" => frameUnitary W a₂
/-- The real parameter set appears inverted in the orbit chart. Inverting
both components restores it and preserves the finite subgroup restriction. -/
theorem adelicFrameNullMeasure_cylinder [IsSimpleRing B] [(μ.prod μ').IsMulLeftInvariant]
    [(μ.prod μ').IsMulRightInvariant] [(dp.prod dp').IsAddHaarMeasure]
    [(ds.prod ds').IsAddLeftInvariant] {E : Type} (d : E → N₁) (V : Set E) (C : Subgroup U) :
    κ (((fun g : N => (k g).1) ⁻¹' ((fun x => (d x).val⁻¹) '' V)) ∩
      ((fun g : N => (k g).2) ⁻¹' (C : Set U))) =
      κ₁ (d '' V) * κ₂ ((N₂).subtype ⁻¹' (C : Set U)) := by
  have hi := adelicFrameNullMeasure_invInvariant σ a ha (μ.prod μ') (dp.prod dp') (ds.prod ds')
  rw [adelicFrameNullMeasure_prod] at hi ⊢
  have : SFinite κ₂ := by unfold triangularGroupMeasure; infer_instance
  exact measure_inverted_cylinder (N₁).subtype (N₂).subtype Subtype.val_injective C d V κ₁ κ₂

end Langlands.Global.WeilSiegel
