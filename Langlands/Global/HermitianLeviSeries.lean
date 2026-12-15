import Langlands.Global.HermitianWignerLevi

/-! # Rational changes of frame in the two adelic series -/
noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura Set Filter
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal.SchwartzBruhatProof Langlands.Automorphic.CuspidalWhittaker
variable {d : ℕ} {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    (b : Basis (Fin d) ℚ (B × B × B))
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

variable (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
open Langlands.Algebra
local notation "Q" => adelicFramePhase σ a
local notation "Γ" => frameLattice B

omit [Module.Finite ℚ B] in
/-- Congruence action on the nondegenerate rational frequencies. -/
def frameLeviFrequency (t : Bˣ) : Equiv.Perm (symmetricFrequency σ) := by
  let e (s : Bˣ) (u : symmetricFrequency σ) : symmetricFrequency σ := by
    refine ⟨s * u.val * σ.units s, ?_⟩
    change σ ((s : B) * (u.val : B) * σ (s : B)) = (s : B) * (u.val : B) * σ (s : B)
    rw [σ.apply_mul, σ.apply_mul, σ.apply_apply, u.property, mul_assoc]
  have he (s : Bˣ) (u : symmetricFrequency σ) : e s⁻¹ (e s u) = u := by
    apply Subtype.ext
    change s⁻¹ * (s * u.val * σ.units s) * σ.units s⁻¹ = u.val
    rw [σ.units_inv, mul_assoc s, inv_mul_cancel_left, mul_inv_cancel_right]
  exact ⟨e t, e t⁻¹, he t, fun u => by simpa using he t⁻¹ u⟩

omit [Module.Finite ℚ B] in
private theorem traceValue_levi (R : Type) [CommRing R] [Algebra ℚ R] (t : Bˣ)
    (u : symmetricFrequency σ) (x : (R ⊗[ℚ] B) × (R ⊗[ℚ] B) × (R ⊗[ℚ] B)) :
    frameTraceValue (σ.baseChange R) (1 ⊗ₜ[ℚ] (a : B)) (1 ⊗ₜ[ℚ] (u.val : B))
      (extendedFrameRight R t x) =
    frameTraceValue (σ.baseChange R) (1 ⊗ₜ[ℚ] (a : B))
      (1 ⊗ₜ[ℚ] ((t : B) * (u.val : B) * σ (t : B))) x := by
  change frameTraceValue _ _ _ (frameRight (1 ⊗ₜ[ℚ] (t : B)) x) = _
  have hm (p q : B) : (1 ⊗ₜ[ℚ] (p * q) : R ⊗[ℚ] B) = (1 ⊗ₜ[ℚ] p) * (1 ⊗ₜ[ℚ] q) := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
  rw [frameTraceValue,frameTraceValue,framePair_right_left,framePair_right_right,
    AlgebraInvolution.baseChange_tmul,hm,hm]
  simp only [← mul_assoc]
  rw [regularTrace_mul_comm R _ _ (1 ⊗ₜ[ℚ] (t : B))]
  simp only [mul_assoc]

omit [Module.Finite ℚ B] in
theorem adelicFramePhase_levi (t : Bˣ) (u : symmetricFrequency σ) (x : Z) :
    Q u (adelicFrameRight t x) = Q (frameLeviFrequency σ t u) x :=
  congrArg₂ splitCharacter (traceValue_levi σ a ℝ t u x.1) (traceValue_levi σ a Af t u x.2)

theorem phaseIntegralSeries_levi (t : Bˣ) (f : Z → ℂ) :
    phaseIntegralSeries (frameHaar b) Q (f ∘ adelicFrameRight t) =
      phaseIntegralSeries (frameHaar b) Q f := by
  unfold phaseIntegralSeries
  refine congrArg₂ (· + ·) (integral_adelicFrameRight b t f) ?_
  rw [← (frameLeviFrequency σ t).tsum_eq]
  apply tsum_congr
  intro u
  rw [← integral_adelicFrameRight b t (fun x => f x * (((Q u x)⁻¹ : Circle) : ℂ))]
  simp only [Function.comp_apply, adelicFramePhase_levi]

variable {Y : Type} [MeasurableSpace Y] (η : Measure Y) [IsFiniteMeasure η]

/-- Right multiplication reindexes the punctured rational lattice for any
family of transformations commuting with it. -/
theorem integral_puncturedThetaMeasure_levi (T : Y → Z ≃ᵐ Z)
    (t : Bˣ) (hT : ∀ γ : Γ, Measurable (fun y : Y => (T y (γ : Z) : Z)))
    (hcomm : ∀ (y : Y) (x : Z), T y (adelicFrameRight t x) = adelicFrameRight t (T y x)) (f : Z → ℂ) :
    (∫ x, f (adelicFrameRight t x) ∂puncturedThetaMeasure Γ η T) =
      ∫ x, f x ∂puncturedThetaMeasure Γ η T := by
  obtain ⟨e,he⟩ := adelicFrameRight_permutes t
  have h0 : e 0 = 0 := Subtype.ext ((he 0).symm.trans (map_zero (adelicFrameRight t)))
  let p : Equiv.Perm {γ : Γ // γ ≠ 0} := e.subtypeEquiv fun γ => by
    rw [← h0, e.injective.ne_iff,h0]
  have hm : MeasurePreserving (continuousFrameRight t) (puncturedThetaMeasure Γ η T)
      (puncturedThetaMeasure Γ η T) := by
    have hc : Measurable (continuousFrameRight t) := (continuousFrameRight t).continuous.measurable
    refine ⟨hc,?_⟩
    ext s hs
    rw [Measure.map_apply hc hs,puncturedThetaMeasure_apply Γ η T hT _ (hc hs),
      puncturedThetaMeasure_apply Γ η T hT _ hs]
    refine Eq.trans ?_ (p.tsum_eq _)
    apply tsum_congr
    intro γ
    change η {y | adelicFrameRight t (T y γ.val) ∈ s} = η {y | T y (e γ.val) ∈ s}
    simp only [← hcomm, he]
  exact hm.integral_comp (continuousFrameRight t).toHomeomorph.measurableEmbedding f

/-- The adelic isometry action commutes with rational right multiplication. -/
theorem adelicUnitaryAction_levi (ha : IsUnit (a : B)) (t : Bˣ) (g : adelicFrameUnitary σ a)
    (x : Z) : adelicUnitaryAction σ a g (adelicFrameRight t x) =
      adelicFrameRight t (adelicUnitaryAction σ a g x) := by
  have hu (R : Type) [CommRing R] [Algebra ℚ R] : IsUnit (1 ⊗ₜ[ℚ] (a : B) : R ⊗[ℚ] B) :=
    ha.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] R ⊗[ℚ] B)
  exact Prod.ext (frameUnitary_right (σ.baseChange ℝ) _ (hu ℝ) g.1⁻¹ (1 ⊗ₜ[ℚ] (t : B)) x.1)
    (frameUnitary_right (σ.baseChange Af) _ (hu Af) g.2⁻¹ (1 ⊗ₜ[ℚ] (t : B)) x.2)

end Langlands.Global.WeilSiegel
