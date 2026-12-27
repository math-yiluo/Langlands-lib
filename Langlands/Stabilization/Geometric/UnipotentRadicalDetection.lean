import Langlands.Stabilization.Geometric.UnipotentParabolicMeasure
import Langlands.Stabilization.Geometric.UnipotentBoundedProof
import Langlands.Stabilization.Geometric.UnipotentInterpolation

/-! # Finite determination of invariant measures on radical cells -/

noncomputable section

open Langlands.Global MeasureTheory
open scoped CategoryTheory.MonObj Classical NNReal ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w r

namespace Langlands.Stabilization.Geometric

open GeometricTests Descent
attribute [local instance] partTopology GlobalCentralTorus.domain_group
  GlobalCentralTorus.domain_hausdorff GlobalCentralTorus.domain_secondCountable
  GlobalCentralTorus.domain_locallyCompact LeviInduction.domainMeasurable LeviInduction.domainBorel

/-- A single family of tests reads all orbital coefficients of every invariant
sigma-finite measure carried by the radical cells of a fixed Levi label.
In particular the measure realizing the constant-term pairing is unique. -/
def UnipotentRadicalDetectionStatement : Prop :=
  UnipotentRadicalSupportStatement.{u,v,w,r,u} → OrbitalMeasureExpansionStatement.{u,u,u} →
  UnipotentInterpolationStatement.{u,u,u} →
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {I : LeviInduction A} {B H : Type u} [Fintype B]
    (P : UnipotentSeries A.D B) (Q : UnipotentSeries I.M.D H) (y : H),
    let i := I.targetIndex Q.P y
    let j := A.G.indices A.V i
    let J := ↥(UnipotentIndices A.G A.V i)
    letI : Fintype J := P.componentFinite i
    let R := P.componentRatios i unipotentBounded
    let supported := fun ρ : Measure (I.Target Q y) =>
      SigmaFinite ρ ∧ ConjugacyInvariant ρ ∧ (∀ᵐ a ∂ρ, a ∈ I.cells Q y)
    let pair := fun (ρ : Measure (I.Target Q y)) (f : A.T.space) =>
      ∫ a : I.Target Q y, f.val ⟨j,a⟩ ∂ρ
    ∃ t : J → A.T.space,
      (∀ b d : J, OrbitalLift.value (R.measure d) (t b) = if d = b then 1 else 0) ∧
      (∀ ρ, supported ρ → ∃ c : J → ℝ≥0,
        ρ = ∑ d : J, (c d : ℝ≥0∞) • (R.measure d).image ∧
        (∀ b, pair ρ (t b) = ((c b : ℝ) : ℂ)) ∧
        (∀ b, c b ≠ 0 ↔ ρ {a | IsConj (R.lifts.rep b).heightPoint a} ≠ 0) ∧
        ∀ f : A.T.space, Integrable (fun a : I.Target Q y => f.val ⟨j,a⟩) ρ ∧
          pair ρ f = ∑ b : J, pair ρ (t b) * OrbitalLift.value (R.measure b) f) ∧
      (∀ ρ σ, supported ρ → supported σ → (∀ b, pair ρ (t b) = pair σ (t b)) → ρ = σ) ∧
      ∀ N N' : I.RadicalMeasure Q.P y, N.measure = N'.measure

end Langlands.Stabilization.Geometric
