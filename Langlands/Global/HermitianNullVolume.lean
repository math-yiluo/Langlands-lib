import Langlands.Global.HermitianLineVolume
import Langlands.Global.HermitianRectangleRatio

/-! # Covolume of the null-vector stabilizer in triangular coordinates -/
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
local notation "L" => adelicFrameLineGroup σ a
local notation "P" => (A × Bf)
local notation "Δ" => MonoidHom.range (frameLineDiagonal σ a)
local notation "J" => adelicFrameSkew σ
local notation "N" => adelicFrameNullGroup σ a
local notation "H" => adelicFrameUnitary σ a
local notation "T" => adelicUnitaryAction σ a
local notation "k" => frameNullInclusion σ a
local notation "Γ" => Subgroup.comap k (MonoidHom.range (frameUnitaryDiagonal σ a))
local notation "Λ" => AddMonoidHom.range (frameShiftDiagonal (B := B))
local notation "Ω" => AddMonoidHom.range (frameSkewDiagonal σ)
local notation "U" => frameLineDomain σ a

attribute [local instance] secondCountable_adelicFrameLineGroup borel_adelicFrameLineGroup
  locallyCompact_adelicFrameLineGroup secondCountable_adelicFrameNullGroup
  borel_adelicFrameNullGroup secondCountable_adelicFrameSkew borel_adelicFrameSkew

omit [Module.Finite ℚ B] in
theorem continuous_frameNullInclusion : Continuous k :=
  (continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_subtype_val.comp continuous_snd)

theorem isDiscrete_rationalFrameNull : IsDiscrete (Γ : Set N) :=
  (isDiscrete_frameUnitaryDiagonal σ a).preimage (f := k)
    (continuous_frameNullInclusion σ a).continuousOn (frameNullInclusion_injective σ a)

theorem frameNullInclusion_range [Nontrivial B] (ha : IsUnit (a:B)) (y : H) :
    y ∈ (k).range ↔ frameOrbitProjection σ a T 0 y =
      frameDiagonal (frameRepresentative σ a 0).val := by
  have he : frameDiagonal (B := B) (0,1,0) = ((0,1,0),(0,1,0)) := by
    simp [frameDiagonal,frameExtension]; exact ⟨rfl,rfl⟩
  rw [frameOrbitProjection,frameRepresentative_zero σ a ha,he,← Subgroup.inv_mem_iff]
  change y⁻¹ ∈ (k).range ↔ ((y⁻¹).1.val (0,1,0),(y⁻¹).2.val (0,1,0)) = ((0,1,0),(0,1,0))
  generalize y⁻¹ = z
  constructor
  · rintro ⟨g,rfl⟩
    exact Prod.ext g.1.property g.2.property
  · intro h
    exact ⟨(⟨z.1,congrArg Prod.fst h⟩,⟨z.2,congrArg Prod.snd h⟩),rfl⟩

variable (ha : IsUnit (a:B))
local notation "e" => adelicFrameNullChart σ a ha

/-- Pull back the line domain and two translation domains through the
adelic chart for the null-vector stabilizer. -/
def frameNullDomain (V : Set P) (Y : Set J) : Set N := e ⁻¹' (U ×ˢ V ×ˢ Y)

variable (ρ : Measure (adelicFrameLineGroup σ a)) (dp : Measure ((ℝ ⊗[ℚ] B) × (Af ⊗[ℚ] B)))
    (ds : Measure (adelicFrameSkew σ))
local notation "κ" => adelicFrameNullMeasure σ a ha ρ dp ds
local notation "F" => frameNullDomain σ a ha

theorem frameNullDomain_mass [SFinite dp] [SFinite ds] {V : Set P} {Y : Set J}
    (hV : IsFiniteAddTransversal Λ dp V) (hY : IsFiniteAddTransversal Ω ds Y) :
    IsFundamentalDomain Γ (F V Y) κ ∧ κ (F V Y) = ρ U * (dp V * ds Y) := by
  have hd := isDiscrete_frameLineDiagonal σ a
  exact (adelicFrameNullChart_triangular σ a ha).fundamentalDomain _ _ ρ dp ds Γ Δ Λ Ω
    (mem_rationalFrameNull_iff σ a ha) (measurableSet_fundamentalDomain Δ hd)
    hV.measurable hY.measurable (fundamentalDomain_unique Δ hd) hV.unique hY.unique

variable [IsSimpleRing B]
variable {r d : ℕ} (c : Basis (Fin r) ℚ (rationalLevels σ))
    (b : Basis (Fin d) ℚ (B × B × B))
    {dx : Measure (ℝ ⊗[ℚ] B)} {dw : Measure σ.realSkew} {dy : Measure (ℝ ⊗[ℚ] B)ˣ}
    {ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B))}
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]

local notation "ξ" => adelicFrameFiber σ a dx dw dy ν
local notation "D" => frameUnitaryDomain σ a

/-- In the zero-level rectangle formula the stabilizer covolume factors as
the line covolume times two additive masses independent of the coefficient. -/
theorem IsNormalizedFrameFamily.null_rectangle_ratio
    (h : IsNormalizedFrameFamily σ a c b dx dw dy ν)
    (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    (μ : Measure H) [μ.IsHaarMeasure] [ρ.IsHaarMeasure]
    [dp.IsAddHaarMeasure] [ds.IsAddHaarMeasure] [SFinite ds]
    {V : Set P} {Y : Set J} (hV : IsFiniteAddTransversal Λ dp V) (hY : IsFiniteAddTransversal Ω ds Y)
    {R : Set H} {E : Set N} {O : Set Z}
    (q : IsOrbitRectangle k (frameOrbitProjection σ a T 0) R E O)
    (hR : MeasurableSet R) (hO : MeasurableSet O) (hR₀ : μ R ≠ 0) (hR₁ : μ R ≠ ∞)
    (hp₀ : κ E * ξ 0 O ≠ 0) (hp₁ : κ E * ξ 0 O ≠ ∞) :
    μ R * (ρ U * (dp V * ds Y)) = μ D * (κ E * ξ 0 O) := by
  have := frameLine_rightInvariant σ a ha hdiv ρ
  obtain ⟨hl,hr,hf⟩ := adelicFrameNullMeasure_invariant σ a ha ρ dp ds
  obtain ⟨hd,hm⟩ := frameNullDomain_mass σ a ha ρ dp ds hV hY
  have hfin : κ (F V Y) ≠ ∞ := by
    rw [hm]
    exact ENNReal.mul_ne_top (frameLineDomain_finite σ a ha hdiv ρ).1
      (ENNReal.mul_ne_top hV.finite hY.finite)
  rw [← hm]
  exact h.rectangle_ratio σ a c b ha hσ hdiv μ (Or.inl rfl)
    («k» := k)
    ⟨(continuous_frameNullInclusion σ a).measurable,frameNullInclusion_injective σ a,
      frameNullInclusion_range σ a ha,hl,hr,hf,countable_of_isDiscrete Γ (isDiscrete_rationalFrameNull σ a),
      hd,hfin,q,hR,hO,hR₀,hR₁,hp₀,hp₁⟩

end Langlands.Global.WeilSiegel
