import Langlands.Global.TriangularGroupMeasure
import Langlands.Global.HermitianNullTopology
import Langlands.Global.HermitianLineReduction

/-! # Triangular coordinates for the adelic null-vector stabilizer -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 950000
open Langlands.Shimura Module Set

namespace Langlands.Global.WeilSiegel


open MeasureTheory MeasureTheory.Measure
open scoped TensorProduct ENNReal

section Local
variable {R D : Type} [CommRing R] [Ring D] [Algebra R D] (σ : AlgebraInvolution R D) (a : D)
local notation "N" => frameNullGroup σ a
local notation "S" => frameSkew σ

local notation "L" => frameLineGroup σ a
variable [TopologicalSpace R] [IsTopologicalRing R] [Module.Finite R D] [Module.Free R D]
    [TopologicalSpace D] [IsTopologicalRing D] [IsModuleTopology R D]
    [MeasurableSpace D] [BorelSpace D] [MeasurableSpace Dˣ] [BorelSpace Dˣ]
    [SecondCountableTopology D]
private local instance : SecondCountableTopology Dˣ := by
  let : SecondCountableTopology Dᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology
private local instance : SecondCountableTopology L := Topology.IsEmbedding.subtypeVal.secondCountableTopology
private local instance : SecondCountableTopology S := Topology.IsEmbedding.subtypeVal.secondCountableTopology

/-- Line, translation and skew coordinates with their Borel structures. -/
def frameNullChart (ha : IsUnit a) (hs : σ a = a) (c : R) (hc : c + c = 1) :
    N ≃ᵐ (L × D × S) := (frameNullHomeomorph σ a ha hs c hc).toMeasurableEquiv

theorem frameNullChart_triangular (ha : IsUnit a) (hs : σ a = a) (c : R) (hc : c + c = 1) :
    IsTriangularGroupChart (frameNullChart σ a ha hs c hc) (fun l x => l.val.val * x) := by
  let e := frameNullChart σ a ha hs c hc
  let f := fun (l : L) (x : D) => e.symm (l,x,0)
  have hf (l : L) (x : D) : e (f l x) = (l,x,0) := e.apply_symm_apply _
  have hmul (g h : N) : (e (g*h)).2.2.val = (e g).2.2.val + (e h).2.2.val +
      (c • (σ ((e g).2.1 + (e g).1.val.val * (e h).2.1) * a *
        ((e g).2.1 + (e g).1.val.val * (e h).2.1)) -
      (c • (σ (e g).2.1 * a * (e g).2.1) + c • (σ (e h).2.1 * a * (e h).2.1)) -
        σ (e g).2.1 * a * (e g).1.val.val * (e h).2.1) := frameNullSkew_mul σ a ha hs c hc g h
  refine ⟨map_mul (frameNullLine σ a ha),frameNullShift_mul σ a ha,
    fun l x m y => (e (f l x * f m y)).2.2, ?_⟩
  intro g h
  apply Subtype.ext
  change (e (g*h)).2.2.val = (e g).2.2.val + (e h).2.2.val +
    (e (f (e g).1 (e g).2.1 * f (e h).1 (e h).2.1)).2.2.val
  rw [hmul,hmul,hf,hf]
  simp

end Local

section Adelic

variable {B : Type} [Ring B] [Algebra ℚ B]
    (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
variable [Module.Finite ℚ B]
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Xf" => (Bf × Bf × Bf)
local notation "Z" => (X × Xf)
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

/-- The two local stabilizers, grouped as a direct product. -/
abbrev adelicFrameNullGroup := frameNullGroup S a₁ × frameNullGroup W a₂

/-- The line factors at infinity and at the finite adeles. -/
abbrev adelicFrameLineGroup := frameLineGroup S a₁ × frameLineGroup W a₂

/-- The two skew subspaces of the extended algebras. -/
abbrev adelicFrameSkew := frameSkew S × frameSkew W

local notation "L" => adelicFrameLineGroup σ a
local notation "N" => adelicFrameNullGroup σ a
local notation "P" => (A × Bf)
local notation "J" => adelicFrameSkew σ

private theorem half_add (R : Type) [CommRing R] [Algebra ℚ R] :
    algebraMap ℚ R (2:ℚ)⁻¹ + algebraMap ℚ R (2:ℚ)⁻¹ = 1 := by
  rw [← map_add,show (2:ℚ)⁻¹ + (2:ℚ)⁻¹ = 1 by norm_num,map_one]

/-- Group corresponding coordinates at infinity and at the finite adeles. -/
def adelicFrameNullChart (ha : IsUnit (a:B)) : N ≃ᵐ (L × P × J) :=
  triangularProductChart
    (frameNullChart S a₁ (ha.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A))
      (realLevel_symmetric σ a) _ (half_add ℝ))
    (frameNullChart W a₂ (ha.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] Bf))
      (by rw [AlgebraInvolution.baseChange_tmul,show σ a = a from sub_eq_zero.mp a.property])
      _ (half_add Af))

/-- Multiplication on the underlying additive line. -/
def adelicFrameLineAction (l : L) (x : P) : P := (l.1.val.val * x.1,l.2.val.val * x.2)

theorem adelicFrameNullChart_triangular (ha : IsUnit (a:B)) :
    IsTriangularGroupChart (adelicFrameNullChart σ a ha) (adelicFrameLineAction σ a) :=
  IsTriangularGroupChart.prod _ _ _ _
    (frameNullChart_triangular S a₁ _ _ _ _) (frameNullChart_triangular W a₂ _ _ _ _)

private local instance : SecondCountableTopology Aˣ := Units.isEmbedding_embedProduct.secondCountableTopology
private local instance : SecondCountableTopology Bfˣ := by
  let : SecondCountableTopology Bfᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  exact Units.isEmbedding_embedProduct.secondCountableTopology

theorem secondCountable_adelicFrameNullGroup : SecondCountableTopology N := by
  let : SecondCountableTopology (frameNullGroup S a₁) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology (frameNullGroup W a₂) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  infer_instance

theorem secondCountable_adelicFrameLineGroup : SecondCountableTopology L := by
  let : SecondCountableTopology (frameLineGroup S a₁) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology (frameLineGroup W a₂) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  infer_instance

theorem secondCountable_adelicFrameSkew : SecondCountableTopology J := by
  let : SecondCountableTopology (frameSkew S) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : SecondCountableTopology (frameSkew W) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  infer_instance

theorem borel_adelicFrameNullGroup : BorelSpace N := by
  let : SecondCountableTopology (frameNullGroup S a₁) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  infer_instance

theorem borel_adelicFrameLineGroup : BorelSpace L := by
  let : SecondCountableTopology (frameLineGroup S a₁) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  infer_instance

theorem borel_adelicFrameSkew : BorelSpace J := by
  let : SecondCountableTopology (frameSkew S) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  infer_instance

variable [IsSimpleRing B]

theorem measurePreserving_adelicFrameLineAction (ha : IsUnit (a:B))
    (dp : Measure P) [dp.IsAddHaarMeasure] (l : L) :
    MeasurePreserving (adelicFrameLineAction σ a l) dp dp := by
  let G : adelicFrameUnitary σ a := (frameLineIsometry S a₁ l.1.val l.1.property,
    frameLineIsometry W a₂ l.2.val l.2.property)
  let β := finBasis ℚ (B × B × B)
  have hm := measurePreserving_splitFrameAction β σ a (realUnitaryAction σ a G⁻¹)
    (finiteUnitaryAction σ a G⁻¹) (adelicUnitaryAction_isometry σ a G⁻¹).1
    (adelicUnitaryAction_isometry σ a G⁻¹).2 ha
  let e : Z ≃ₜ+ (P × (A × A) × (Bf × Bf)) := {
    toFun z := ((z.1.1,z.2.1),z.1.2,z.2.2)
    invFun z := ((z.1.1,z.2.1),(z.1.2,z.2.2))
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_add' := fun _ _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  apply measurePreserving_first_of_split dp (frameHaar β) e hm _ (fun z => rfl)
  unfold adelicFrameLineAction
  fun_prop

/-- Transport of the three coordinate measures to the adelic stabilizer. -/
def adelicFrameNullMeasure (ha : IsUnit (a:B)) (μ : Measure L) (dp : Measure P) (ds : Measure J) :
    Measure N := triangularGroupMeasure (adelicFrameNullChart σ a ha) μ dp ds

theorem adelicFrameNullMeasure_invariant (ha : IsUnit (a:B))
    (μ : Measure L) (dp : Measure P) (ds : Measure J)
    [SFinite μ] [SFinite dp] [SFinite ds] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    [dp.IsAddHaarMeasure] [ds.IsAddLeftInvariant] :
    (adelicFrameNullMeasure σ a ha μ dp ds).IsMulLeftInvariant ∧
    (adelicFrameNullMeasure σ a ha μ dp ds).IsMulRightInvariant ∧
    SFinite (adelicFrameNullMeasure σ a ha μ dp ds) := by
  have := borel_adelicFrameNullGroup σ a
  have := borel_adelicFrameLineGroup σ a
  have := borel_adelicFrameSkew σ
  have h := adelicFrameNullChart_triangular σ a ha
  refine ⟨h.leftInvariant _ _ μ dp ds (measurePreserving_adelicFrameLineAction σ a ha dp),
    h.rightInvariant _ _ μ dp ds, ?_⟩
  unfold adelicFrameNullMeasure triangularGroupMeasure
  infer_instance

end Adelic
end Langlands.Global.WeilSiegel
