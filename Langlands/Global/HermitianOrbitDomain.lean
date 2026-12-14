import Langlands.Global.HermitianRationalOrbits
import Langlands.Global.HermitianFrameSupport
import Langlands.Global.EisensteinConstantTerm.QuotientUnfolding

/-! # Unfolding the theta measure onto stabilizer domains -/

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

/-- The union of translates of the ambient domain by representatives of the
rational stabilizer cosets. -/
def frameOrbitDomain (i : rationalLevels σ) : Set H :=
  ⋃ x : rationalFrameFiber σ a i, j (frameTransport σ a ha hdiv i x) • s

variable [Module.Finite ℚ B] [MeasurableSpace H] [MeasurableMul H]
    (hj : Function.Injective j) (hs : MeasurableSet s)
    (ht : ∀ y, ∃! g : j.range, (g : H) * y ∈ s) (μ : Measure H)

include hj hs ht in
theorem isFundamentalDomain_frameOrbitDomain (i : rationalLevels σ) :
    IsFundamentalDomain ((frameStabilizer σ a i).map j) (frameOrbitDomain σ a ha hdiv j s i) μ := by
  apply EisensteinConstantTerm.isFundamentalDomain_iUnion_smul (Γ := j.range) _ hs ht
    (fun x => j (frameTransport σ a ha hdiv i x)) (fun _ => ⟨_,rfl⟩)
    (existsUnique_frameTransport_map σ a ha hdiv i j hj)
  rintro _ ⟨g,_,rfl⟩
  exact ⟨g,rfl⟩

variable [μ.IsMulLeftInvariant]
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

/-- Push the measure on the rational stabilizer domain forward along the inverse
action on the chosen representative. -/
def frameOrbitMeasure (T : H → Z ≃ᵐ Z) (i : rationalLevels σ) : Measure Z :=
  (μ.restrict (frameOrbitDomain σ a ha hdiv j s i)).map
    (fun y => T y (frameDiagonal (frameRepresentative σ a i).val))

include hj hs ht in
theorem puncturedThetaMeasure_eq_sum_orbit [IsFiniteMeasure (μ.restrict s)]
    (T : H → Z ≃ᵐ Z) (hT : ∀ γ : frameLattice B, Measurable fun y => T y γ)
    (hact : ∀ g y x, T (j g * y) (frameDiagonal x) = T y (frameDiagonal (g.val.symm x))) :
    puncturedThetaMeasure (frameLattice B) (μ.restrict s) T =
      Measure.sum (frameOrbitMeasure σ a ha hdiv j s μ T) := by
  let : Countable B := (finBasis ℚ B).equivFun.injective.countable
  ext S hA
  rw [puncturedThetaMeasure_apply _ _ _ hT S hA, Measure.sum_apply _ hA,
    ← (rationalFrameFiberEquiv σ a).tsum_eq, ENNReal.tsum_sigma']
  refine tsum_congr fun i => ?_
  let v := (frameRepresentative σ a i).val
  let f := fun y => T y (frameDiagonal v)
  have hf : Measurable f := hT (frameLatticeEquiv v)
  let r := fun x => j (frameTransport σ a ha hdiv i x)
  have hr := RankinSelbergGlobal.Unfolding.pairwise_disjoint_smul ht r (fun x => ⟨_,rfl⟩)
    (existsUnique_frameTransport_map σ a ha hdiv i j hj)
  change _ = (μ.restrict (⋃ x, r x • s)).map f S
  rw [Measure.map_apply hf hA, Measure.restrict_apply (hf hA), inter_iUnion,
    measure_iUnion (fun x y hxy => (hr hxy).mono inter_subset_right inter_subset_right)
      (fun x => (hf hA).inter (hs.const_smul (r x)))]
  refine tsum_congr fun x => ?_
  rw [← measure_preimage_mul μ (r x), Measure.restrict_apply' hs]
  apply congrArg μ
  ext y
  change (T y (frameDiagonal x.val) ∈ S ∧ y ∈ s) ↔
    (T (j (frameTransport σ a ha hdiv i x) * y) (frameDiagonal (frameRepresentative σ a i).val) ∈ S ∧
      r x * y ∈ r x • s)
  rw [hact, frameTransport_inv, mem_smul_set_iff_inv_smul_mem, smul_eq_mul, inv_mul_cancel_left]

include hj hs ht in
/-- A per-level orbital integral formula suffices for the weighted theta identity. -/
theorem isFrameUnfolding_of_orbitMeasure
    (dx : Measure A) (dw : Measure σ.realSkew) (dy : Measure Aˣ)
    (ν : rationalLevels σ → Measure Xf) (m : rationalLevels σ → ℝ)
    [IsFiniteMeasure (μ.restrict s)] (hμ : μ.restrict s ≠ 0) (hm : ∀ i, 0 ≤ m i)
    (U : H → X ≃L[ℝ] X) (V : H → Xf ≃ₜ+ Xf)
    (hT : ∀ γ : frameLattice B, Measurable fun y => splitFrameAction (U y) (V y) γ)
    (hi : ∀ y, (∀ x, realFrameValue σ a (U y x) = realFrameValue σ a x) ∧
      ∀ x, finiteFrameValue σ a (V y x) = finiteFrameValue σ a x)
    (hact : ∀ g y x, splitFrameAction (U (j g * y)) (V (j g * y)) (frameDiagonal x) =
      splitFrameAction (U y) (V y) (frameDiagonal (g.val.symm x)))
    (horb : ∀ i, frameOrbitMeasure σ a ha hdiv j s μ (fun y => splitFrameAction (U y) (V y)) i =
      ENNReal.ofReal (m i) • (frameMeasure σ a dx dw dy i).prod (ν i)) :
    IsFrameUnfolding σ a dx dw dy ν m (μ.restrict s) U V := by
  refine ⟨hμ, hm, hT, ae_of_all _ hi, ?_⟩
  rw [puncturedThetaMeasure_eq_sum_orbit σ a ha hdiv j s hj hs ht μ _ hT hact, funext horb]
  rfl

end Langlands.Global.WeilSiegel
