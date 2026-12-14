import Langlands.Global.HermitianBoxFourier

/-! # Normalized Hermitian frame fibers over a division algebra -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField Filter Topology Set
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
open Langlands.Automorphic.CuspidalWhittaker
variable {r d : ℕ}
variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] (σ : AlgebraInvolution ℚ B)
    (a : rationalLevels σ) (c : Basis (Fin r) ℚ (rationalLevels σ))
    (b : Basis (Fin d) ℚ (B × B × B))
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "Z" => ((A × A × A) × (Bf × Bf × Bf))
local notation "μ₀" => frameHaar b
local notation "Q" => adelicFramePhase σ a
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
private local instance : T2Space Af := Shimura.t2Space_finiteAdeles ℚ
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

local notation "Xf" => (Bf × Bf × Bf)
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : SecondCountableTopology Aˣ := Units.isEmbedding_embedProduct.secondCountableTopology
private local instance : LocallyCompactSpace Aˣ := by
  let : CompleteSpace A := FiniteDimensional.complete ℝ A
  exact Units.isOpenEmbedding_val.locallyCompactSpace
private local instance : MeasurableSpace (RowVector ℚ r) := borel _
private local instance : BorelSpace (RowVector ℚ r) := ⟨rfl⟩
private local instance : MeasurableSpace Af := borel _
private local instance : BorelSpace Af := ⟨rfl⟩

local notation "V" => (Fin r → ℝ)
local notation "Y" => (Fin r → Af)
local notation "P" => (A × σ.realSkew × Aˣ)
local notation "X" => (A × A × A)
variable [IsSimpleRing B]

/-- At a rational level, the tuple equation recovers the actual finite Hermitian value. -/
theorem finiteLevelTuple_eq_iff (x : Xf) (t : rationalLevels σ) :
    finiteLevelTuple σ a c x = finiteRationalTuple σ c t ↔ finiteFrameValue σ a x = finiteLevel σ t := by
  constructor
  · intro hx
    have ha : σ.baseChange Af (finiteLevel σ a) = finiteLevel σ a := by
      rw [finiteLevel, AlgebraInvolution.baseChange_tmul, sub_eq_zero.mp a.property]
      rfl
    have he : σ.baseChange Af (finiteFrameValue σ a x) = finiteFrameValue σ a x :=
      framePair_swap _ _ ha x x
    rw [← traceLevelLift_of_symmetric σ c Af he]
    change traceLevelLift σ c Af (finiteLevelTuple σ a c x) = _
    rw [hx]
    exact traceLevelLift_rational σ c Af t
  · intro hx
    rw [finiteLevelTuple, hx]
    exact funext (traceLevelTuple_rational σ c Af t)

/-- The archimedean Haar factors and finite rational fibers come from compatible
product normalizations and continuous disintegration over all finite levels. -/
def IsNormalizedFrameFamily (dx : Measure A) (dw : Measure σ.realSkew) (dy : Measure Aˣ)
    (ν : rationalLevels σ → Measure Xf) : Prop :=
  ∃ (dv : Measure V) (μ : Measure Xf) (ρ : Measure Y) (ξ : Y → Measure Xf),
    dv.IsAddHaarMeasure ∧ μ.IsAddHaarMeasure ∧ ρ.IsAddHaarMeasure ∧
    IsFrameProductNormalization σ a c b dx dw dy dv μ ρ ∧
    (∀ y, IsFiniteMeasureOnCompacts (ξ y)) ∧
    HasContinuousFiberDensity (finiteLevelTuple σ a c) μ ρ ξ ∧
    ν = ξ ∘ finiteRationalTuple σ c

variable {dx : Measure (ℝ ⊗[ℚ] B)} {dw : Measure σ.realSkew} {dy : Measure (ℝ ⊗[ℚ] B)ˣ}
    {ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B))}

theorem IsNormalizedFrameFamily.ae_level (h : IsNormalizedFrameFamily σ a c b dx dw dy ν)
    (t : rationalLevels σ) : ∀ᵐ x ∂ν t, finiteFrameValue σ a x = finiteLevel σ t := by
  obtain ⟨_, _, _, ξ, _, _, _, _, _, hd, rfl⟩ := h
  exact (hd.1 (finiteRationalTuple σ c t)).mono fun x hx => (finiteLevelTuple_eq_iff σ a c x t).mp hx

theorem IsNormalizedFrameFamily.finite_on_compacts (h : IsNormalizedFrameFamily σ a c b dx dw dy ν)
    (t : rationalLevels σ) : IsFiniteMeasureOnCompacts (ν t) := by
  obtain ⟨_, _, _, _, _, _, _, _, hf, _, rfl⟩ := h
  exact hf _

variable [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure]

set_option maxHeartbeats 950000 in
/-- Construct the normalized families for arbitrary initial additive Haar measures. -/
theorem exists_normalizedFrameFamily (ha : IsUnit (a : B)) (hσ : σ.IsSecondKind)
    (hdiv : ∀ u : B, u ≠ 0 → IsUnit u) :
    ∃ dy : Measure Aˣ, dy.IsHaarMeasure ∧ ∃ ν : rationalLevels σ → Measure Xf,
      IsNormalizedFrameFamily σ a c b dx dw dy ν := by
  obtain ⟨dy, hy, dv, hv, μ, hμ, ρ, hρ, hn⟩ := exists_frameProductNormalization σ a c b dx dw
  have hu : ∀ t : rationalLevels σ, t ≠ 0 → IsUnit (t : B) := fun t ht =>
    hdiv _ (fun h => ht (Subtype.ext h))
  obtain ⟨ξ, hf, hd⟩ := hn.exists_finite_disintegration σ a c b hu
    (hasCompactOpenPhaseSums b σ a ha hσ hdiv)
  exact ⟨dy, hy, _, dv, μ, ρ, ξ, hv, hμ, hρ, hn, hf, hd, rfl⟩

set_option maxHeartbeats 950000 in
/-- A constant nonnegative mass on the normalized fibers gives the kernel limit. -/
theorem IsNormalizedFrameFamily.kernelLimit [dy.IsHaarMeasure]
    (h : IsNormalizedFrameFamily σ a c b dx dw dy ν) (ha : IsUnit (a : B))
    (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u) {m : ℝ} (hm : 0 ≤ m) :
    IsFrameKernelLimit b σ a c (adelicFrameMeasure σ a dx dw dy ν (fun _ => m)) m := by
  obtain ⟨dv, μ, ρ, ξ, hv, hμ, hρ, hn, hf, hd, rfl⟩ := h
  let e := finBasis ℚ B
  let L := Submodule.span ℤ (range e)
  let : Submodule.IsLattice ℚ L := ⟨Submodule.fg_span (finite_range e),
    eq_top_iff.mpr (e.span_eq.ge.trans (Submodule.span_mono Submodule.subset_span))⟩
  exact hn.kernelLimit σ a c b hd ha hσ hdiv (isFrameFourierBox b σ a L ha) hm

end Langlands.Global.WeilSiegel
