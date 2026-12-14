import Langlands.Global.HermitianFiberInvariance
import Langlands.Global.HermitianOrbitProduct
import Langlands.Global.OrbitRectangle

/-! # Integration on Hermitian orbits from one rectangle per level -/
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

/-- The right orbit map at the diagonal representative of a rational level. -/
def frameOrbitProjection (T : H → Z ≃ᵐ Z) (i : rationalLevels σ) (y : H) : Z :=
  T y (frameDiagonal (frameRepresentative σ a i).val)

/-- A stabilizer with finite rational covolume and one normalized rectangle
lying over a conull orbit. The rational subgroup is pulled back from the ambient group. -/
def HasFrameOrbitRectangle (T : H → Z ≃ᵐ Z) (i : rationalLevels σ) (ξ : Measure Z) (m : ℝ) : Prop :=
  let p := frameOrbitProjection σ a T i
  (∀ᵐ x ∂ξ, x ∈ range p) ∧
  ∃ (K : Type) (_ : Group K) (_ : MeasurableSpace K) (_ : MeasurableMul K)
    (k : K →* H) (κ : Measure K) (D : Set K) (R : Set H) (E : Set K) (W : Set Z),
    Measurable k ∧ Function.Injective k ∧
    (∀ y, y ∈ k.range ↔ p y = frameDiagonal (frameRepresentative σ a i).val) ∧
    κ.IsMulLeftInvariant ∧ κ.IsMulRightInvariant ∧ SFinite κ ∧
    Countable (j.range.comap k) ∧ IsFundamentalDomain (j.range.comap k) D κ ∧
    κ D ≠ ∞ ∧ (κ D).toReal = m ∧
    IsOrbitRectangle k p R E W ∧ MeasurableSet R ∧ MeasurableSet W ∧
    μ R ≠ 0 ∧ μ R ≠ ∞ ∧ κ E * ξ W = μ R

variable [TopologicalSpace H] [T2Space H] [SecondCountableTopology H] [SigmaCompactSpace H]
    [BorelSpace H] [MeasurableInv H] [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsMulRightInvariant]
    [IsSimpleRing B] {d r : ℕ} (b : Basis (Fin d) ℚ (B × B × B))
    (e : Basis (Fin r) ℚ (rationalLevels σ)) (hσ : σ.IsSecondKind)
    (dx : Measure (ℝ ⊗[ℚ] B)) (dw : Measure σ.realSkew) (dy : Measure (ℝ ⊗[ℚ] B)ˣ)
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]
    (ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B))) (hn : IsNormalizedFrameFamily σ a e b dx dw dy ν)
    (U : H → ((ℝ ⊗[ℚ] B) × (ℝ ⊗[ℚ] B) × (ℝ ⊗[ℚ] B)) ≃L[ℝ] ((ℝ ⊗[ℚ] B) × (ℝ ⊗[ℚ] B) × (ℝ ⊗[ℚ] B))) (V : H → ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B)) ≃ₜ+ ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B)))
    (hi : ∀ y, (∀ x, realFrameValue σ a (U y x) = realFrameValue σ a x) ∧
      ∀ x, finiteFrameValue σ a (V y x) = finiteFrameValue σ a x)

local notation "T" => (fun y => splitFrameAction (U y) (V y))
variable (hcont : ∀ x, Continuous fun y => splitFrameAction (U y) (V y) x)
    (hmul : ∀ y g x, splitFrameAction (U (y * g)) (V (y * g)) x =
      splitFrameAction (U g) (V g) (splitFrameAction (U y) (V y) x))
    (hrat : ∀ g x, splitFrameAction (U (j g)) (V (j g)) (frameDiagonal x) =
      frameDiagonal (g.val.symm x))

include ha hσ hdiv hn hi hcont hmul hrat in
/-- Right equivariance, invariance of normalized fibers and a rectangle give
stabilizer integration with the given covolume. -/
theorem hasFrameOrbitProduct_of_rectangle (i : rationalLevels σ) (m : ℝ)
    (h : HasFrameOrbitRectangle σ a j μ T i (adelicFrameFiber σ a dx dw dy ν i) m) :
    HasFrameOrbitProduct σ a j μ T i (adelicFrameFiber σ a dx dw dy ν i) m := by
  obtain ⟨hr,K,gK,mK,mulK,k,κ,D,R,E,W,hk,hki,hstab,hl,hri,hκ,hct,hD,hf,hm,hR,hRm,hW,h0,hfin,he⟩ := h
  let v := (frameRepresentative σ a i).val
  have hΓ : (j.range.comap k).map k = (frameStabilizer σ a i).map j := by
    have hg : ∀ g, j g ∈ k.range ↔ g ∈ frameStabilizer σ a i := by
      intro g
      rw [hstab]
      change T (j g) (frameDiagonal v) = frameDiagonal v ↔ g.val v = v
      rw [hrat, frameDiagonal_injective.eq_iff, LinearEquiv.symm_apply_eq, eq_comm]
    ext y
    constructor
    · rintro ⟨z,⟨g,hg'⟩,rfl⟩
      exact ⟨g, (hg g).mp ⟨z,hg'.symm⟩, hg'⟩
    · rintro ⟨g,hg',rfl⟩
      obtain ⟨z,hz⟩ := (hg g).mpr hg'
      exact ⟨z,⟨g,hz.symm⟩,hz⟩
  have := hn.finite_fiber b σ a dx dw dy ν e ha hσ hdiv i
  refine ⟨K,gK,mK,mulK,k,κ,_,D,hk,hki,hΓ,hl,hκ,inferInstance,hct,hD,hf,hm,?_⟩
  apply hR.orbitProduct k _ R E W κ _ hk μ hRm hW h0 hfin he (hcont _) hr
  · intro z y
    change T (k z * y) (frameDiagonal v) = T y (frameDiagonal v)
    rw [hmul]
    exact congrArg (T y) ((hstab (k z)).mp ⟨z,rfl⟩)
  · intro y z hyz
    have h1 := (hstab 1).mp (one_mem _)
    have hy : y * z⁻¹ ∈ k.range := by
      apply (hstab _).mpr
      unfold frameOrbitProjection at hyz h1 ⊢
      rw [hmul, hyz, ← hmul, mul_inv_cancel, h1]
    obtain ⟨w, hw⟩ := hy
    exact ⟨w, by rw [hw, inv_mul_cancel_right]⟩
  · intro g
    exact ⟨T g, hn.measurePreserving b σ a dx dw dy ν e (U g) (V g) (hi g).1 (hi g).2
      ha hσ hdiv i, fun y => hmul y g _⟩

include ha hσ hdiv hn hi hcont hmul hrat hj hs ht in
/-- A normalized rectangle at each rational level suffices for theta unfolding. -/
theorem isFrameUnfolding_of_rectangles (m : rationalLevels σ → ℝ)
    [IsFiniteMeasure (μ.restrict s)] (hμ : μ.restrict s ≠ 0)
    (h : ∀ i, HasFrameOrbitRectangle σ a j μ T i (adelicFrameFiber σ a dx dw dy ν i) (m i)) :
    IsFrameUnfolding σ a dx dw dy ν m (μ.restrict s) U V := by
  apply isFrameUnfolding_of_orbitProduct σ a ha hdiv j s hj hs ht μ dx dw dy ν m hμ U V
    (fun γ => (hcont γ).measurable) hi
  · intro g y x
    change T (j g * y) (frameDiagonal x) = T y _
    rw [hmul,hrat]
  · exact fun i => hasFrameOrbitProduct_of_rectangle σ a ha hdiv j μ b e hσ dx dw dy ν hn
      U V hi hcont hmul hrat i (m i) (h i)

end Langlands.Global.WeilSiegel
