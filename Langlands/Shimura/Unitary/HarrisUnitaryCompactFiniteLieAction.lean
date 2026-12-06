import Langlands.Representation.Archimedean.ContinuousFiniteVectorsGKModule
import Langlands.Shimura.Unitary.HarrisUnitaryCompactFiniteRealization
import Langlands.Shimura.Unitary.HarrisUnitarySquareMeanDifferential

/-! # The differentiated action on the compact-finite Hilbert vectors -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.QuotientIntegration

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Δ : Subgroup (HarrisUnitaryGroup n I d)} {L : HarrisUnitaryQuotientL2 n I d Δ}
  {σ : HarrisUnitaryGroup n I d →* (H →L[ℂ] H)}

local instance compactFiniteLieSmoothAddCommGroup :
    AddCommGroup (harrisUnitarySmoothQuotient n I d Δ) :=
  Submodule.addCommGroup _

attribute [local instance 100] LieRing.ofAssociativeRing

namespace HarrisUnitaryCompactFiniteRealization

variable (R : HarrisUnitaryCompactFiniteRealization L σ)

set_option hygiene false in
local notation "V" => (harrisUnitaryFinite (n := n) (I := I) (d := d) σ).toSubmodule
set_option hygiene false in
local notation "ρ" => (harrisUnitaryFinite (n := n) (I := I) (d := d) σ).toRepresentation

/-- The Lie action transported from the smooth quotient constituent to the compact-finite
vectors of the Hilbert representation. -/
def lieAction : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ V :=
  R.finiteEquiv.lieConj.toLieHom.comp R.summand.lieAction

/-- The compact-finite equivalence intertwines the Lie actions. -/
theorem lieAction_finiteEquiv (X : HarrisUnitaryLieAlgebra n I) (f : R.summand.space) :
    R.lieAction X (R.finiteEquiv f) = R.finiteEquiv (R.summand.lieAction X f) := by
  change R.finiteEquiv (R.summand.lieAction X (R.finiteEquiv.symm (R.finiteEquiv f))) = _
  rw [LinearEquiv.symm_apply_apply]

/-- The norm-one compact comparison identifies the two compact actions under the
compact-finite equivalence. -/
theorem finiteEquiv_compactAction (k : harrisUnitaryK n I d) (f : R.summand.space) :
    R.finiteEquiv (R.summand.compactAction ((harrisUnitaryCompactComparison n I d).symm k) f) =
      ρ k (R.finiteEquiv f) := by
  let kₛ := (harrisUnitaryCompactComparison n I d).symm k
  apply Subtype.ext
  apply R.isometry.injective
  change R.isometry (R.finiteEquiv (R.summand.compactAction kₛ f)).val =
    R.isometry (σ kₛ.val (R.finiteEquiv f).val)
  rw [R.finiteEquiv_apply, R.intertwines, R.finiteEquiv_apply]
  exact (congrArg L.smoothEmbedding (R.summand.compactAction_apply kₛ f)).trans
    (L.smoothEmbedding_equivariant kₛ.val f.val)

/-- The transported Lie action is the Hilbert-space derivative along every Harris tangent
curve. -/
theorem hasDerivAt_lieAction [CompactSpace (LeftQuotient Δ)]
    {γ : ℝ → HarrisUnitaryGroup n I d} {X : HarrisUnitaryLieAlgebra n I}
    (hγ : IsHarrisUnitaryTangent γ X) (v : V) :
    HasDerivAt (fun t => σ (γ t) (v : H)) (R.lieAction X v : H) 0 := by
  obtain ⟨f, rfl⟩ := R.finiteEquiv.surjective v
  have hd := hasDerivAt_harrisUnitary_rightAction L (harrisUnitarySmoothLieAction Δ)
    isHarrisUnitarySmoothQuotientDifferential_harrisUnitarySmoothLieAction hγ f.val
  rw [hasDerivAt_iff_tendsto_slope, R.isometry.isometry.tendsto_nhds_iff,
    R.lieAction_finiteEquiv, R.finiteEquiv_apply, R.summand.lieAction_apply]
  let A := R.isometry.toLinearMap.restrictScalars ℝ
  have hcurve : A ∘ (fun t => σ (γ t) (R.finiteEquiv f).val) =
      fun t => L.rightAction (γ t) (L.smoothEmbedding f.val) := by
    funext t
    change R.isometry (σ (γ t) (R.finiteEquiv f).val) = _
    rw [R.intertwines, R.finiteEquiv_apply]
  have hslope : R.isometry ∘ slope (fun t => σ (γ t) (R.finiteEquiv f).val) 0 =
      slope (fun t => L.rightAction (γ t) (L.smoothEmbedding f.val)) 0 := by
    funext t
    change A (slope (fun s => σ (γ s) (R.finiteEquiv f).val) 0 t) = _
    rw [← A.slope_comp, hcurve]
  rw [hslope]
  exact hasDerivAt_iff_tendsto_slope.mp hd

set_option maxHeartbeats 600000 in
/-- The transported Lie action and the compact restriction give a Harish-Chandra module
for the Harris archimedean pair. -/
theorem isGKModule_lieAction [CompactSpace (LeftQuotient Δ)]
    (hσ : IsContinuousRepresentation σ) :
    (harrisUnitaryPair n I d).IsGKModule ρ R.lieAction := by
  apply (harrisUnitaryPair n I d).isGKModule_continuousFinite
  · intro x
    exact hσ.comp (continuous_subtype_val.prodMk continuous_const)
  · intro γ X hγ v
    exact R.hasDerivAt_lieAction (γ := fun t => (γ t).val) (X := X) hγ v
  · intro k X v
    obtain ⟨f, rfl⟩ := R.finiteEquiv.surjective v
    let kₛ := (harrisUnitaryCompactComparison n I d).symm k
    have had : (harrisUnitaryStabilizerPair n I d).ad kₛ X = (harrisUnitaryPair n I d).ad k X := by
      change HarrisUnitaryGroup.adjoint n I d kₛ.val X = harrisUnitaryAd n I d k.val X
      rw [harrisUnitaryStabilizer_adjoint_eq]
      rfl
    have hcov : ρ k (R.lieAction X (R.finiteEquiv f)) =
        R.lieAction ((harrisUnitaryPair n I d).ad k X) (ρ k (R.finiteEquiv f)) := by
      calc
        ρ k (R.lieAction X (R.finiteEquiv f)) =
            R.finiteEquiv (R.summand.compactAction kₛ (R.summand.lieAction X f)) :=
          (congrArg (ρ k) (R.lieAction_finiteEquiv X f)).trans
            (R.finiteEquiv_compactAction k (R.summand.lieAction X f)).symm
        _ = R.finiteEquiv (R.summand.lieAction ((harrisUnitaryPair n I d).ad k X)
              (R.summand.compactAction kₛ f)) := by
          rw [← had]
          exact congrArg R.finiteEquiv (R.summand.isGKModule.2.2.2 kₛ X f)
        _ = R.lieAction ((harrisUnitaryPair n I d).ad k X) (ρ k (R.finiteEquiv f)) :=
          (R.lieAction_finiteEquiv _ _).symm.trans
            (congrArg (R.lieAction ((harrisUnitaryPair n I d).ad k X)) (R.finiteEquiv_compactAction k f))
    exact congrArg (fun w : V => (w : H)) hcov

end HarrisUnitaryCompactFiniteRealization

end Langlands.Shimura
