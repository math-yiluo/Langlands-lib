import Langlands.Global.HermitianProjectionRatio
import Langlands.Global.HermitianAxisMass

/-! # Positivity of finite congruence orbits at the distinguished levels -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
open Langlands.Shimura Module Set TopologicalSpace
open scoped NNReal

namespace Langlands.Global.WeilSiegel
open MeasureTheory MeasureTheory.Measure

/-- Positive mass for a set whose inverse images under a countable collection of
level preserving additive homeomorphisms cover almost all of a nonzero fiber. -/
theorem HasContinuousFiberDensity.pos_of_cover {X Y : Type*} [AddCommGroup X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
    [T2Space X] [LocallyCompactSpace X] [SecondCountableTopology X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
    {q : X → Y} {μ : Measure X} {ρ : Measure Y} {ν : Y → Measure X}
    [μ.IsAddHaarMeasure] [IsFiniteMeasureOnCompacts ρ] [ρ.IsOpenPosMeasure]
    [∀ y, IsFiniteMeasureOnCompacts (ν y)]
    (hd : HasContinuousFiberDensity q μ ρ ν) (hq : Continuous q) {y : Y} (hy : ν y ≠ 0)
    {S : Set X} (hs : MeasurableSet S) (T : ℕ → X ≃ₜ+ X) (ht : ∀ i x, q (T i x) = q x)
    (hcov : ∀ᵐ x ∂ν y, ∃ i, T i x ∈ S) : 0 < ν y S := by
  apply pos_iff_ne_zero.mpr
  intro hz
  have hall (i : ℕ) : ∀ᵐ x ∂ν y, T i x ∉ S := by
    have : (μ.map (T i)).IsAddHaarMeasure := (T i).isAddHaarMeasure_map μ
    obtain ⟨m,hm⟩ : ∃ m : ℝ≥0, μ.map (T i) = m • μ := ⟨_,isAddLeftInvariant_eq_smul _ _⟩
    have he : (ν y).map (T i) = m • ν y := hd.map_fiber hq (T i).toHomeomorph (ht i) m hm y
    have h0 : ν y (T i ⁻¹' S) = 0 := by
      rw [← map_apply (f := ⇑(T i)) (T i).continuous.measurable hs,he,Measure.smul_apply,hz,smul_zero]
    exact ae_iff.mpr (by simpa only [not_not,Set.preimage] using h0)
  have : NeZero (ν y) := ⟨hy⟩
  obtain ⟨x,⟨i,hi⟩,hx⟩ := (hcov.and (ae_all_iff.mpr hall)).exists
  exact hx i hi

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
local notation "a₂" => (1 : Af) ⊗ₜ[ℚ] (a:B)
local notation "W" => σ.baseChange Af
private local instance : MeasurableSpace Af := borel _
private local instance : BorelSpace Af := ⟨rfl⟩
local notation "Uf" => extendedFrameUnitary σ a Af

/-- Rational level represented by the chosen axis. -/
def FrameAxis.index (s : FrameAxis) (a : rationalLevels σ) : rationalLevels σ := match s with
  | first => a
  | middle => 0

variable {r d : ℕ} [IsSimpleRing B] (c : Basis (Fin r) ℚ (rationalLevels σ))
    (b : Basis (Fin d) ℚ (B × B × B))
    {dx : Measure (ℝ ⊗[ℚ] B)} {dw : Measure σ.realSkew} {dy : Measure (ℝ ⊗[ℚ] B)ˣ}
    {ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B))}
    (ha : IsUnit (a : B)) (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    {I : AddSubgroup (Af ⊗[ℚ] B)} (H : IsFrameCongruenceLevel (σ.baseChange Af) ((1:Af) ⊗ₜ[ℚ] (a:B)) I)
local notation "C" => frameCongruenceSubgroup H
local notation "u" => IsUnit.unit (IsUnit.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] Bf) ha)

include ha hσ hdiv in
private theorem axis_cover [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]
    (hn : IsNormalizedFrameFamily σ a c b dx dw dy ν) (ho : IsOpen (I : Set Bf)) (s : FrameAxis) :
    ∀ᵐ x ∂ν (s.index σ a), ∃ i, (denseSeq Uf i).val x ∈ s.orbit (a := u) H := by
  have hr : frameExtension Af (frameRepresentative σ a (s.index σ a)).val = s.vector := by
    cases s
    · rw [FrameAxis.index,frameRepresentative_coeff]
      simp [frameExtension,FrameAxis.vector]; rfl
    · rw [FrameAxis.index,frameRepresentative_zero σ a ha]
      simp [frameExtension,FrameAxis.vector]; rfl
  filter_upwards [hn.ae_finiteFrameOrbit σ a c b ha hσ hdiv (s.index σ a)] with x hx
  obtain ⟨g,hg⟩ := hx
  rw [hr] at hg
  have hp : IsOpen {z : Uf | z*g⁻¹ ∈ C} :=
    (isOpen_frameCongruenceSubgroup H ho).preimage (continuous_id.mul continuous_const)
  obtain ⟨i,hi⟩ := (denseRange_denseSeq Uf).exists_mem_open hp
    ⟨g,show g*g⁻¹ ∈ C by rw [mul_inv_cancel]; exact (C).one_mem⟩
  exact ⟨i,denseSeq Uf i * g⁻¹,hi,congrArg (denseSeq Uf i).val hg⟩

include ha hσ hdiv in
/-- Both distinguished orbits have strictly positive finite mass for a compact
open congruence lattice over the finite adeles of a division algebra. -/
theorem IsNormalizedFrameFamily.axis_pos [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]
    (hn : IsNormalizedFrameFamily σ a c b dx dw dy ν) (hc : IsCompact (I : Set Bf))
    (ho : IsOpen (I : Set Bf)) (s : FrameAxis) :
    0 < (ν (s.index σ a) (s.orbit (a := u) H)).toReal := by
  have hk : IsCompact (s.orbit (a := u) H) :=
    (isCompact_frameCongruenceSubgroup H (ha.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] Bf))
      hc ho).image (continuous_frameUnitary_eval W a₂ s.vector)
  have : IsFiniteMeasureOnCompacts (ν (s.index σ a)) := hn.finite_on_compacts σ a c b _
  refine ENNReal.toReal_pos ?_ hk.measure_lt_top.ne
  have hz := hn.ne_zero σ a c b hσ hdiv (s.index σ a)
  have hcover := axis_cover σ a c b ha hσ hdiv H hn ho s
  obtain ⟨_,μ,ρ,ξ,_,hμ,hρ,_,hf,hd,rfl⟩ := hn
  let T (i : ℕ) : Xf ≃ₜ+ Xf := (finiteUnitaryAction σ a (1,denseSeq Uf i)).symm
  have hq : Continuous (finiteLevelTuple σ a c) :=
    (IsModuleTopology.continuous_of_linearMap (traceLevelLinear σ c Af)).comp
      (continuous_finiteFrameValue σ a)
  refine (hd.pos_of_cover hq (y := finiteRationalTuple σ c (s.index σ a)) hz hk.measurableSet T
    ?_ hcover).ne'
  intro i x
  have he : finiteFrameValue σ a (T i x) = finiteFrameValue σ a x := (denseSeq Uf i).property x x
  rw [finiteLevelTuple,he]; rfl

end Langlands.Global.WeilSiegel
