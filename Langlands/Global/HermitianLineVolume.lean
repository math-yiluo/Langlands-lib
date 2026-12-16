import Langlands.Global.HermitianNullTransversals

/-! # Finite covolume of the rational Hermitian line isometries -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 350000
open Langlands.Shimura Module Set

namespace Langlands.Global.WeilSiegel


open MeasureTheory MeasureTheory.Measure
open scoped TensorProduct ENNReal
open LeftCosetSpace

section Local
variable {R D : Type} [CommRing R] [Ring D] [Algebra R D] (σ : AlgebraInvolution R D) (a : D)
    [TopologicalSpace R] [TopologicalSpace D] [IsTopologicalRing D] [IsModuleTopology R D]
    [T2Space D]
local notation "L" => frameLineGroup σ a

/-- In a Hermitian line isometry the inverse is determined continuously by
its underlying algebra element. Thus a compact bound on that element suffices. -/
theorem compact_frameLineGroup (ha : IsUnit a) {C : Set D} (hc : IsCompact C) :
    ∃ K : Set L, IsCompact K ∧ ∀ u : L, u.val.val ∈ C → u ∈ K := by
  let f : D → D := fun x => (↑ha.unit⁻¹ : D) * σ x * a
  have hs : Continuous σ := IsModuleTopology.continuous_of_linearMap σ.linear
  have hf : Continuous f := by unfold f; fun_prop
  have hop : Continuous (MulOpposite.op : D → Dᵐᵒᵖ) := MulOpposite.opHomeomorph.continuous
  have he := Units.isClosedEmbedding_embedProduct.comp
    (isClosed_frameLineGroup σ a).isClosedEmbedding_subtypeVal
  refine ⟨_,he.isCompact_preimage (hc.prod (hc.image (hop.comp hf))),?_⟩
  intro u hu
  have heq : f u.val.val = (↑u.val⁻¹ : D) := by
    have hp : σ u.val.val * a * u.val.val = a := u.property
    have h : f u.val.val * u.val.val = 1 := by
      unfold f
      rw [mul_assoc _ a, mul_assoc, ← mul_assoc (σ _), hp]
      exact ha.unit.inv_val
    exact (show f u.val.val = (f u.val.val * u.val.val) * (↑u.val⁻¹ : D) by
      rw [mul_assoc, Units.mul_inv, mul_one]).trans (by rw [h,one_mul])
  exact ⟨hu,u.val.val,hu,congrArg MulOpposite.op heq⟩

end Local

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
local notation "Δ" => MonoidHom.range (frameLineDiagonal σ a)

attribute [local instance] secondCountable_adelicFrameLineGroup borel_adelicFrameLineGroup

theorem locallyCompact_adelicFrameLineGroup : LocallyCompactSpace L := by
  let : LocallyCompactSpace Aˣ := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  let : LocallyCompactSpace Bfᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
  let : LocallyCompactSpace Bfˣ := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  let : LocallyCompactSpace (frameLineGroup S a₁) := (isClosed_frameLineGroup S a₁).locallyCompactSpace
  let : LocallyCompactSpace (frameLineGroup W a₂) := (isClosed_frameLineGroup W a₂).locallyCompactSpace
  infer_instance

attribute [local instance] locallyCompact_adelicFrameLineGroup

theorem isDiscrete_frameLineDiagonal : IsDiscrete (Δ : Set L) := by
  rw [SetLike.isDiscrete_iff_discreteTopology]
  have := SetLike.isDiscrete_iff_discreteTopology.mp (isDiscrete_frameShiftDiagonal (B := B))
  let f : L → P := fun z => (z.1.val.val,z.2.val.val)
  have hf : Continuous f := by unfold f; fun_prop
  have hm (γ : Δ) : f γ.val ∈ (frameShiftDiagonal (B := B)).range := by
    obtain ⟨_,x,rfl⟩ := γ
    exact ⟨x.val.val,rfl⟩
  apply DiscreteTopology.of_continuous_injective
    (f := fun γ : Δ => (⟨_,hm γ⟩ : (frameShiftDiagonal (B := B)).range))
  · exact (hf.comp continuous_subtype_val).subtype_mk _
  · intro x y h
    exact Subtype.ext (Prod.ext (Subtype.ext (Units.ext (congrArg (fun z => z.val.1) h)))
      (Subtype.ext (Units.ext (congrArg (fun z => z.val.2) h))))

/-- The chosen Borel transversal for left translation by rational isometries. -/
def frameLineDomain : Set L := fundamentalDomain Δ (isDiscrete_frameLineDiagonal σ a)

local notation "U" => frameLineDomain σ a

theorem frameLineDomain_ne_zero (μ : Measure L) [μ.IsHaarMeasure] : μ U ≠ 0 := by
  have := countable_of_isDiscrete Δ (isDiscrete_frameLineDiagonal σ a)
  exact (isFundamentalDomain Δ (isDiscrete_frameLineDiagonal σ a) μ).measure_ne_zero (NeZero.ne μ)

theorem frameLineDomain_finite_of_reduction (ha : IsUnit (a:B)) (h : HasCompactLineReduction σ a)
    (μ : Measure L) [μ.IsHaarMeasure] : HasFiniteDomainMass Δ μ (μ U) := by
  obtain ⟨C,D,hC,hD,h⟩ := h
  obtain ⟨K,hK,hk⟩ := compact_frameLineGroup S a₁
    (ha.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A)) hC
  obtain ⟨M,hM,hm⟩ := compact_frameLineGroup W a₂
    (ha.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] Bf)) hD
  apply HasDyadicCover.finite_mass Δ (isDiscrete_frameLineDiagonal σ a) μ
  apply hasDyadicCover_of_compact Δ ((hK.prod hM).image (continuous_inv (G := L)))
  intro x
  obtain ⟨t,ht,hu,hv⟩ := h (x.1⁻¹).val (x.2⁻¹).val (x.1⁻¹).property (x.2⁻¹).property
  let z : frameLineGroup σ (a:B) := ⟨t,ht⟩
  let γ : Δ := ⟨frameLineDiagonal σ a z,z,rfl⟩
  refine ⟨γ⁻¹,x⁻¹ * γ.val,⟨hk _ hu,hm _ hv⟩,?_⟩
  simp only [mul_inv_rev,inv_inv,Subgroup.coe_inv]

variable [IsSimpleRing B]

theorem frameLineDomain_finite (ha : IsUnit (a:B)) (hdiv : ∀ x : B, x ≠ 0 → IsUnit x)
    (μ : Measure L) [μ.IsHaarMeasure] : HasFiniteDomainMass Δ μ (μ U) :=
  frameLineDomain_finite_of_reduction σ a ha (hasCompactLineReduction σ a ha hdiv) μ

theorem frameLine_rightInvariant (ha : IsUnit (a:B)) (hdiv : ∀ x : B, x ≠ 0 → IsUnit x)
    (μ : Measure L) [μ.IsHaarMeasure] : μ.IsMulRightInvariant :=
  (frameLineDomain_finite σ a ha hdiv μ).rightInvariant Δ (isDiscrete_frameLineDiagonal σ a) μ

end Langlands.Global.WeilSiegel
