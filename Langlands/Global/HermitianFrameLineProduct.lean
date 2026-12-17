import Langlands.Global.HermitianFrameRealInclusion
import Langlands.Global.HermitianFrameMatchedLevels

/-! # Trace-compatible measures on the adelic unitary line -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution Langlands.LinearLieGroup
open Module MeasureTheory
open scoped TensorProduct ENNReal NNReal Classical

namespace Langlands.Global.WeilSiegel
attribute [local instance] finiteAdelicBorel

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    {σ τ : AlgebraInvolution ℚ B} {Λ : Subring B} {m : ℕ} {a a' : rationalLevels σ}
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
private local instance : MeasurableSpace Bfˣ := borel _
private local instance : BorelSpace Bfˣ := ⟨rfl⟩
local notation "a₂" => ((1 : Af) ⊗ₜ[ℚ] (a:B))
local notation "a₂'" => ((1 : Af) ⊗ₜ[ℚ] (a':B))
local notation "S" => σ.baseChange ℝ
local notation "W" => σ.baseChange Af
local notation "L₁" => frameLineGroup S (realLevel σ a)
local notation "L₁'" => frameLineGroup S (realLevel σ a')
local notation "L₂" => frameLineGroup W a₂
local notation "L₂'" => frameLineGroup W a₂'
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
private local instance : CompleteSpace A := FiniteDimensional.complete ℝ _
private local instance : SecondCountableTopology Bfᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
private local instance : SecondCountableTopology Bfˣ := Units.isEmbedding_embedProduct.secondCountableTopology
private local instance : LocallyCompactSpace Bfᵐᵒᵖ := MulOpposite.opHomeomorph.symm.isClosedEmbedding.locallyCompactSpace
private local instance : LocallyCompactSpace Bfˣ := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
private local instance : LocallyCompactSpace L₂ := (isClosed_frameLineGroup W a₂).locallyCompactSpace
private local instance : SecondCountableTopology L₂ := Topology.IsEmbedding.subtypeVal.secondCountableTopology
local notation "j" => (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A)

/-- On each finite congruence subgroup the line measure and multiplier mass
multiply to the given similitude measure. -/
def HasFrameLineFactorization (a : rationalLevels σ) (ht : IsFrameAdjoint σ (a:B) τ)
    (μ : Measure τ.FiniteAdelicPoints) (ρ : Measure (frameLineGroup W ((1:Af) ⊗ₜ[ℚ] (a:B))))
    (v : Set Afˣ → ℝ≥0∞) : Prop :=
  ∀ Γ : Subring B, τ.IsStableOrder Γ → ∀ N : ℕ, N ≠ 0 →
    v (frameMultiplierLevel τ Γ N) ≠ 0 ∧ v (frameMultiplierLevel τ Γ N) ≠ ∞ ∧
    ρ (ht.finiteInclusion ⁻¹' (τ.congruencePoints Γ N : Set (τ.baseChange Af).similitudes)) *
      v (frameMultiplierLevel τ Γ N) = μ (τ.congruencePoints Γ N)

/-- The product of the restriction from the real slice and the finite line measure. -/
def frameLineProduct (a : rationalLevels σ) (ht : IsFrameAdjoint σ (a:B) τ)
    (ν : Measure τ.realSlice) (ρ : Measure (frameLineGroup W ((1:Af) ⊗ₜ[ℚ] (a:B)))) :
    Measure (adelicFrameLineGroup σ a) :=
  (ν.comap (IsFrameAdjoint.realInclusion (a := a) ht)).prod ρ

variable {μ : Measure τ.FiniteAdelicPoints} {v : Set Afˣ → ℝ≥0∞}
    {ht : IsFrameAdjoint σ (a:B) τ}
    {ρ : Measure (frameLineGroup (σ.baseChange Af) ((1:Af) ⊗ₜ[ℚ] (a:B)))}

omit [Module.Finite ℚ B] in
theorem HasFrameLineFactorization.weighted (h : HasFrameLineFactorization a ht μ ρ v)
    (β : Basis (Fin m) ℝ σ.realSkew) :
    HasFrameLineNormalization a ht β μ (Real.toNNReal (frameLineWeight a ht β) • ρ) v := by
  intro Γ hΓ N hn
  obtain ⟨h₀,hfin,he⟩ := h Γ hΓ N hn
  refine ⟨h₀,hfin,?_⟩
  rw [Measure.smul_apply, ← he]
  change ENNReal.ofReal _ * _ * _ = _
  rw [mul_assoc,mul_comm]

variable [IsSimpleRing B] {ν : Measure τ.realSlice} [ν.IsHaarMeasure] {c : ℝ}

theorem frameLineWeight_pos (a : rationalLevels σ) (ht : IsFrameAdjoint σ (a:B) τ)
    (β : Basis (Fin m) ℝ σ.realSkew) : 0 < frameLineWeight a ht β :=
  Real.sqrt_pos.2 (abs_pos.2 ((LinearMap.BilinForm.nondegenerate_iff_det_ne_zero _).mp
    τ.realSkewTraceForm_nondegenerate))

/-- Transfer the real determinant to the finite factor. -/
theorem frameLineProduct_eq_smul [ρ.IsHaarMeasure] (hd : τ.HasSliceTraceDensity ν c)
    (β : Basis (Fin m) ℝ σ.realSkew) {η : Measure L₁} [η.IsHaarMeasure]
    (he : ((IsFrameAdjoint.lineTwist (a := a) ht).lie (ht.unit.map j)).HasExponentialDensity η
      τ.realSkewTraceForm (frameLineWeight a ht β)⁻¹) :
    frameLineProduct a ht ν ρ = Real.toNNReal c • η.prod (Real.toNNReal (frameLineWeight a ht β) • ρ) := by
  have hw := frameLineWeight_pos a ht β
  have hc := hd.pos
  let x := Real.toNNReal (c * frameLineWeight a ht β)
  have hx : 0 < x := Real.toNNReal_pos.mpr (mul_pos hc hw)
  have : (x • η).IsHaarMeasure := Measure.IsHaarMeasure.nnreal_smul η hx.ne'
  have := ht.haar_realInclusion (a := a) ν
  have hs := he.nnreal_smul x
  rw [show (x:ℝ) = c * frameLineWeight a ht β from Real.coe_toNNReal _ (mul_pos hc hw).le,
    mul_assoc, mul_inv_cancel₀ hw.ne', mul_one] at hs
  have heq := ((IsFrameAdjoint.lineTwist (a := a) ht).lie (ht.unit.map j)).eq_of_hasExponentialDensity
    τ.realSkewTraceForm_nondegenerate hc hs (ht.density_realInclusion (a := a) hd)
  unfold frameLineProduct
  rw [heq, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, ← Real.toNNReal_mul hc.le]

/-- For division algebras the line volumes agree for a common multiplier
factorization, common real density and compatible finite trace volumes. -/
theorem HasFrameLineFactorization.line_mass_eq
    (hσ : σ.IsSecondKind) (hΛ : σ.IsStableOrder Λ) (hdiv : ∀ z : B, z ≠ 0 → IsUnit z)
    (hone : (a':B) = 1) {ht' : IsFrameAdjoint σ (a':B) σ}
    {μ' : Measure σ.FiniteAdelicPoints} [μ.IsHaarMeasure] [μ'.IsHaarMeasure]
    {ν' : Measure σ.realSlice} [ν'.IsHaarMeasure]
    {ρ' : Measure L₂'} [ρ.IsHaarMeasure] [ρ'.IsHaarMeasure]
    (hc : AreFiniteCongruenceTraceCompatible σ τ μ' μ Λ)
    (hd : τ.HasSliceTraceDensity ν c) (hd' : σ.HasSliceTraceDensity ν' c)
    (hf : HasFrameLineFactorization a ht μ ρ v) (hf' : HasFrameLineFactorization a' ht' μ' ρ' v) :
    frameLineProduct a ht ν ρ (frameLineDomain σ a) =
      frameLineProduct a' ht' ν' ρ' (frameLineDomain σ a') := by
  let : Submodule.IsLattice ℚ (frameSkewLattice σ Λ) := frameSkewLattice_isLattice hΛ
  let b := Module.finBasis ℤ (frameSkewLattice σ Λ)
  let β := frameRealSkewBasis hΛ b
  have hm := HasFrameLineNormalization.matched hσ hΛ (b := b) hc (hf.weighted β) (hf'.weighted β)
  have : (Real.toNNReal (frameLineWeight a ht β) • ρ).IsHaarMeasure :=
    Measure.IsHaarMeasure.nnreal_smul ρ (Real.toNNReal_pos.mpr (frameLineWeight_pos a ht β)).ne'
  have : (Real.toNNReal (frameLineWeight a' ht' β) • ρ').IsHaarMeasure :=
    Measure.IsHaarMeasure.nnreal_smul ρ' (Real.toNNReal_pos.mpr (frameLineWeight_pos a' ht' β)).ne'
  obtain ⟨η,η',hη,hη',he,he',h⟩ := hm.line_mass_eq (ha := ht.unit) (ha' := ht'.unit)
    hone hσ hΛ hdiv (ht.lineTwist (a := a)) (ht'.lineTwist (a := a')) β
  rw [frameLineProduct_eq_smul (ht := ht) (a := a) hd β he,
    frameLineProduct_eq_smul (ht := ht') (a := a') hd' β he']
  exact congrArg (fun x : ℝ≥0∞ => Real.toNNReal c • x) h

end Langlands.Global.WeilSiegel
