import Langlands.Global.HermitianZeroLevelVolume

/-! # Comparing stabilizer covolumes with a single measured orbit rectangle -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

open MeasureTheory MeasureTheory.Measure Module Set Langlands.Shimura
open scoped TensorProduct ENNReal Pointwise

namespace Langlands.Global.WeilSiegel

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
local notation "H" => adelicFrameUnitary σ a
open LeftCosetSpace
variable [IsSimpleRing B]
local notation "ι" => frameUnitaryDiagonal σ a
local notation "T" => adelicUnitaryAction σ a

/-- A stabilizer model with a finite rational domain and one orbit rectangle
of positive finite mass in both the ambient and product measures. -/
structure IsMeasuredFrameRectangle (μ : Measure H) (i : rationalLevels σ) (η : Measure Z)
    {K : Type} [Group K] [MeasurableSpace K] [MeasurableMul K]
    (k : K →* H) (κ : Measure K) (F : Set K) (R : Set H) (E : Set K) (W : Set Z) : Prop where
  measurable : Measurable k
  injective : Function.Injective k
  stabilizer : ∀ y, y ∈ k.range ↔ frameOrbitProjection σ a T i y =
    frameDiagonal (frameRepresentative σ a i).val
  left : κ.IsMulLeftInvariant
  right : κ.IsMulRightInvariant
  sFinite : SFinite κ
  countable : Countable ((ι).range.comap k)
  domain : IsFundamentalDomain ((ι).range.comap k) F κ
  finite : κ F ≠ ∞
  rectangle : IsOrbitRectangle k (frameOrbitProjection σ a T i) R E W
  measurable_ambient : MeasurableSet R
  measurable_base : MeasurableSet W
  ambient_ne_zero : μ R ≠ 0
  ambient_ne_top : μ R ≠ ∞
  product_ne_zero : κ E * η W ≠ 0
  product_ne_top : κ E * η W ≠ ∞

variable {r d : ℕ} (c : Basis (Fin r) ℚ (rationalLevels σ))
    (b : Basis (Fin d) ℚ (B × B × B))
    {dx : Measure (ℝ ⊗[ℚ] B)} {dw : Measure σ.realSkew} {dy : Measure (ℝ ⊗[ℚ] B)ˣ}
    {ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B))}
    [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]

local notation "ξ" => adelicFrameFiber σ a dx dw dy ν
local notation "D" => frameUnitaryDomain σ a

/-- At zero and at the coefficient, the ratio of the two covolumes is the
ratio of the ambient rectangle mass to the product of the two side masses. -/
theorem IsNormalizedFrameFamily.rectangle_ratio
    (h : IsNormalizedFrameFamily σ a c b dx dw dy ν) (ha : IsUnit (a : B))
    (hσ : σ.IsSecondKind) (hdiv : ∀ u : B, u ≠ 0 → IsUnit u)
    (μ : Measure H) [μ.IsHaarMeasure] {i : rationalLevels σ} (hi : i = 0 ∨ i = a)
    {K : Type} [Group K] [MeasurableSpace K] [MeasurableMul K]
    {k : K →* H} {κ : Measure K} {F : Set K} {R : Set H} {E : Set K} {W : Set Z}
    (q : IsMeasuredFrameRectangle σ a μ i (ξ i) k κ F R E W) :
    μ R * κ F = μ D * (κ E * ξ i W) := by
  let s := μ R / (κ E * ξ i W)
  have hs : s ≠ ∞ := ENNReal.div_ne_top q.ambient_ne_top q.product_ne_zero
  have hsE : s * (κ E * ξ i W) = μ R :=
    ENNReal.div_mul_cancel q.product_ne_zero q.product_ne_top
  have hsF : s * κ F ≠ ∞ := ENNReal.mul_ne_top hs q.finite
  have hrect : HasFrameOrbitRectangle σ a ι μ T i (ξ i) (s * κ F).toReal := by
    have := q.left
    have := q.right
    have := q.sFinite
    refine ⟨h.ae_adelicFrameOrbit σ a c b ha hσ hdiv i,
      K, inferInstance, inferInstance, inferInstance, k, s • κ, F, R, E, W,
      q.measurable, q.injective, q.stabilizer, inferInstance, inferInstance, inferInstance,
      q.countable, q.domain.mono smul_absolutelyContinuous, ?_, ?_, q.rectangle,
      q.measurable_ambient, q.measurable_base, q.ambient_ne_zero, q.ambient_ne_top, ?_⟩
    · exact hsF
    · rfl
    · exact (mul_assoc s (κ E) (ξ i W)).trans hsE
  obtain ⟨hD,h₀,h₁⟩ := h.distinguished_rectangles σ a c b ha hσ hdiv μ
  have hf := hasFiniteFrameStabilizerVolume σ a ha hσ hdiv
  have he : (s * κ F).toReal = (μ D).toReal := by
    rcases hi with hi | hi <;> subst i
    · exact (h.distinguished_masses_of_stabilizers σ a c b ha hσ hdiv μ hf hrect h₁).1
    · exact (h.distinguished_masses_of_stabilizers σ a c b ha hσ hdiv μ hf h₀ hrect).2
  have hmass := congrArg ENNReal.ofReal he
  rw [ENNReal.ofReal_toReal hsF, ENNReal.ofReal_toReal hD.1] at hmass
  rw [← hsE, ← hmass, mul_right_comm]

end Langlands.Global.WeilSiegel
