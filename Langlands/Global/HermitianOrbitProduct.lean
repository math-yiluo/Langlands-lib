import Langlands.Global.HermitianOrbitDomain
import Langlands.Global.OrbitProduct

/-! # Stabilizer covolumes in Hermitian frame unfolding -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 950000

open MeasureTheory MeasureTheory.Measure Module Set Langlands.Shimura
open scoped TensorProduct ENNReal Pointwise

namespace Langlands.Global.WeilSiegel

variable {B : Type} [Ring B] [Algebra ℚ B] [Nontrivial B]
    (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ) (ha : IsUnit (a : B))
    (hdiv : ∀ t : B, t ≠ 0 → IsUnit t)
    {H : Type*} [Group H] (j : frameUnitary σ (a : B) →* H) (s : Set H)
variable [Module.Finite ℚ B] [MeasurableSpace H] [MeasurableMul₂ H]
    (hj : Function.Injective j) (hs : MeasurableSet s)
    (ht : ∀ y, ∃! g : j.range, (g : H) * y ∈ s) (μ : Measure H)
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
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩

/-- Stabilizer integration data at a rational level. The group `K` can depend on
that level. The real coefficient records the finite stabilizer covolume. -/
def HasFrameOrbitProduct (T : H → Z ≃ᵐ Z) (i : rationalLevels σ) (ξ : Measure Z) (m : ℝ) : Prop :=
  ∃ (K : Type) (_ : Group K) (_ : MeasurableSpace K) (_ : MeasurableMul K)
    (k : K →* H) (κ : Measure K) (Γ : Subgroup K) (D : Set K),
    Measurable k ∧ Function.Injective k ∧ Γ.map k = (frameStabilizer σ a i).map j ∧
    κ.IsMulLeftInvariant ∧ SFinite κ ∧ SFinite ξ ∧ Countable Γ ∧
    IsFundamentalDomain Γ D κ ∧ κ D ≠ ∞ ∧ (κ D).toReal = m ∧
    IsOrbitProduct k μ κ ξ (fun y => T y (frameDiagonal (frameRepresentative σ a i).val))

include hj hs ht in
/-- A product formula on the group evaluates the integral on the unfolded domain. -/
theorem HasFrameOrbitProduct.measure (T : H → Z ≃ᵐ Z) (i : rationalLevels σ)
    (ξ : Measure Z) (m : ℝ) (h : HasFrameOrbitProduct σ a j μ T i ξ m) :
    0 ≤ m ∧ frameOrbitMeasure σ a ha hdiv j s μ T i = ENNReal.ofReal m • ξ := by
  obtain ⟨K, gK, mK, mMul, k, κ, Γ, D, hk, hki, hΓ, hl, hκ, hξ, hct, hD, hf, rfl, hp⟩ := h
  refine ⟨ENNReal.toReal_nonneg, ?_⟩
  rw [ENNReal.ofReal_toReal hf]
  let : Countable B := (finBasis ℚ B).equivFun.injective.countable
  have hm : MeasurableSet (frameOrbitDomain σ a ha hdiv j s i) :=
    MeasurableSet.iUnion fun x => hs.const_smul (j (frameTransport σ a ha hdiv i x))
  have ht' : ∀ y, ∃! g : Γ.map k, (g : H) * y ∈ frameOrbitDomain σ a ha hdiv j s i := by
    rw [hΓ]
    apply RankinSelbergGlobal.Unfolding.existsUnique_mem_iUnion_smul (Γ := j.range) _ ht
      (fun x => j (frameTransport σ a ha hdiv i x)) (fun _ => ⟨_,rfl⟩)
      (existsUnique_frameTransport_map σ a ha hdiv i j hj)
    rintro _ ⟨g,_,rfl⟩
    exact ⟨g,rfl⟩
  exact IsOrbitProduct.map_restrict k μ κ ξ _ hk hki Γ _ hm ht' hp hD

include ha hdiv hj hs ht in
/-- Theta unfolding with coefficients given by the stabilizer covolumes. -/
theorem isFrameUnfolding_of_orbitProduct [μ.IsMulLeftInvariant]
    (dx : Measure A) (dw : Measure σ.realSkew) (dy : Measure Aˣ)
    (ν : rationalLevels σ → Measure Xf) (m : rationalLevels σ → ℝ)
    [IsFiniteMeasure (μ.restrict s)] (hμ : μ.restrict s ≠ 0)
    (U : H → X ≃L[ℝ] X) (V : H → Xf ≃ₜ+ Xf)
    (hT : ∀ γ : frameLattice B, Measurable fun y => splitFrameAction (U y) (V y) γ)
    (hi : ∀ y, (∀ x, realFrameValue σ a (U y x) = realFrameValue σ a x) ∧
      ∀ x, finiteFrameValue σ a (V y x) = finiteFrameValue σ a x)
    (hact : ∀ g y x, splitFrameAction (U (j g * y)) (V (j g * y)) (frameDiagonal x) =
      splitFrameAction (U y) (V y) (frameDiagonal (g.val.symm x)))
    (hp : ∀ i, HasFrameOrbitProduct σ a j μ (fun y => splitFrameAction (U y) (V y)) i
      ((frameMeasure σ a dx dw dy i).prod (ν i)) (m i)) :
    IsFrameUnfolding σ a dx dw dy ν m (μ.restrict s) U V := by
  have he := fun i => HasFrameOrbitProduct.measure σ a ha hdiv j s hj hs ht μ _ i _ _ (hp i)
  exact isFrameUnfolding_of_orbitMeasure σ a ha hdiv j s hj hs ht μ dx dw dy ν m hμ
    (fun i => (he i).1) U V hT hi hact (fun i => (he i).2)

end Langlands.Global.WeilSiegel
