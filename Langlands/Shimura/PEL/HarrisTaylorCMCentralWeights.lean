import Langlands.Shimura.PEL.HarrisTaylorCMBettiCohomology
import Langlands.Shimura.Unitary.HarrisUnitaryCentralSplitting
import Mathlib.Algebra.DirectSum.Module

/-! # The differential and scalar weights of the Harris CM coefficients -/

noncomputable section

open NumberField _root_.Algebra
open scoped Classical TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

section CentralWeights

variable {n : ℕ} {I : Type} [DecidableEq I] {d : I}
  {V : Type} [AddCommGroup V] [Module ℂ V]
  (τ : Representation ℂ (HarrisRealGroup n I d) V)

/-- The weight `m` space of the positive split central scalars in the real representation. -/
def harrisSplitCentralWeightSpace (m : ℤ) : Submodule ℂ V where
  carrier := {v | ∀ r : ℝˣ, (0 : ℝ) < r.val →
    τ (harrisSplitCentralScalar n I d r) v = (r.val : ℂ) ^ m • v}
  zero_mem' := fun _ _ => by simp
  add_mem' hv hw r hr := by
    change τ (harrisSplitCentralScalar n I d r) (_ + _) = _
    rw [map_add, smul_add, hv r hr, hw r hr]
  smul_mem' c v hv r hr := by
    change τ (harrisSplitCentralScalar n I d r) (c • v) = _
    rw [map_smul, hv r hr, smul_comm]

/-- Centrality makes every real group element preserve the scalar weight spaces. -/
theorem harrisSplitCentralWeightSpace_invariant (m : ℤ)
    (g : HarrisRealGroup n I d) (v : V) (hv : v ∈ harrisSplitCentralWeightSpace τ m) :
    τ g v ∈ harrisSplitCentralWeightSpace τ m := by
  intro r hr
  change τ (harrisSplitCentralScalar n I d r) (τ g v) = _
  have h := (harrisSplitCentralScalar_commute n I d r g).map τ
  rw [← Module.End.mul_apply, h.eq, Module.End.mul_apply, hv r hr, map_smul]

/-- The algebraic scalar weight decomposition and the effect of differentiating it. -/
def HasHarrisCentralWeightDecomposition
    (ξ : HarrisLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V) : Prop :=
  DirectSum.IsInternal (harrisSplitCentralWeightSpace τ) ∧
    (∀ (m : ℤ) (X : HarrisLieAlgebra n I) (v : V), v ∈ harrisSplitCentralWeightSpace τ m →
      ξ X v ∈ harrisSplitCentralWeightSpace τ m) ∧
    ∀ (m : ℤ) (v : V), v ∈ harrisSplitCentralWeightSpace τ m →
      ξ (harrisSplitCentralLieGenerator n I) v = (m : ℂ) • v

/-- The norm-one tangent relation is the restriction of the real similitude relation. -/
private theorem harrisUnitaryTangent_inclusion_aux
    (γ : ℝ → HarrisUnitaryGroup n I d) (X : HarrisUnitaryLieAlgebra n I)
    (h : IsHarrisUnitaryTangent γ X) :
    IsHarrisTangent n I d (fun t => (harrisArchimedeanInvolution n I d).unitaryInclusion (γ t))
      (harrisUnitaryLieInclusion n I X) := by
  refine ⟨?_, ?_, h.2⟩
  · change (harrisArchimedeanInvolution n I d).unitaryInclusion (γ 0) = 1
    rw [h.1, map_one]
  · change HasDerivAt (fun _ : ℝ => (1 : ℂ)) 0 0
    exact hasDerivAt_const _ _

/-- A similitude differential restricts to the differential on the norm-one group. -/
theorem IsHarrisDifferential.unitary
    {τ : Representation ℂ (HarrisRealGroup n I d) V}
    {ξ : HarrisLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V}
    (hξ : IsHarrisDifferential τ ξ) :
    IsHarrisUnitaryDifferential (τ.comp (harrisArchimedeanInvolution n I d).unitaryInclusion)
      (ξ.comp (harrisUnitaryLieInclusion n I)) := by
  intro γ X h w ℓ
  exact hξ _ _ (harrisUnitaryTangent_inclusion_aux γ X h) w ℓ

end CentralWeights

namespace PEL.HarrisTaylorCMWeilLevel

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {L : Type} [Field L] [NumberField L] [IsCMField L]
  [IsQuadraticExtension ℚ L] [Algebra L F]
  {τ₀ : L →+* ℂ}
  (C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap L F) τ₀))
  {K : Type} [Field K] [NumberField K]
  {W : Type} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

/-- The actual algebraic coefficient representation has a complexified differential, and
the restriction to the positive split scalar has its internal integral weight decomposition. -/
def CMHarrisCoefficientCentralWeightsStatement : Prop :=
  ∀ [Module.Finite K W] [Algebra K ℂ],
    ∃ ξ : HarrisLieAlgebra n (E →+* ℝ) →ₗ⁅ℂ⁆ Module.End ℂ (ℂ ⊗[K] W),
      IsHarrisDifferential (cmHarrisRealCoefficientRep D C ρ) ξ ∧
      HasHarrisCentralWeightDecomposition (cmHarrisRealCoefficientRep D C ρ) ξ

end PEL.HarrisTaylorCMWeilLevel
end Langlands.Shimura
