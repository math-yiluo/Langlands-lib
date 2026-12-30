import Langlands.Stabilization.Local.WeightedReal.Equisingular
import Langlands.Endoscopy.Weighted.RaoFormsProof
import Langlands.Endoscopy.Weighted.RaoExponential
import Langlands.Endoscopy.Weighted.RaoGrading
import Langlands.GroupScheme.Lie.AdjointTangentBracket
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Real orbital measures for an adapted cocharacter -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open Langlands.GroupScheme Langlands.Endoscopy SimultaneousTransfer Langlands.QuotientIntegration
open Langlands.Endoscopy.Weighted Unramified
open scoped CategoryTheory.MonObj ENNReal SimultaneousTransfer.PointInstances Transfer.Archimedean
open scoped Langlands.GroupScheme.Lie.FieldLie Langlands.Endoscopy.Weighted.RationalLie

set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1500000

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- The neutral orbital measure of `exp X * z` is, up to a positive scalar,
the restriction of the compact average of the full determinant density,
provided the parabolic fixes the twisted point `z`. -/
def RealRaoOrbitStatement
    {M : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffine M.X.left]
    [IsAffineHom M.X.hom] [Smooth M.X.hom] (τ : M ≅ M) (p z : rationalPoints M)
    (χ : (Gm (Spec (CommRingCat.of ℝ))).toGrp ⟶ M)
    (X : RationalLie.Space M) (β : LinearMap.BilinForm ℝ (RationalLie.Space M))
    {α : Type} [Fintype α] (i : (α → ℝ) →ₗ[ℝ] RationalLie.Space M)
    (K : Subgroup (rationalPoints M)) (dm : Measure (rationalPoints M))
    [dm.IsHaarMeasure] [dm.IsMulRightInvariant]
    (dk : Measure K) [dk.IsHaarMeasure] (dx : Measure (α → ℝ)) [dx.IsAddHaarMeasure] : Prop :=
  letI : FiniteDimensional ℝ (RationalLie.Space M) :=
    LinearEquiv.finiteDimensional (Lie.coordinateEquiv (Lie.finiteCoordinates M) ℝ).symm
  let B := rationalTwist τ
  let Q := (Dynamic.parabolic χ).rationalPoints
  let S := Set.range fun g => B.conj g p
  let W := RationalLie.weightsFrom χ
  let J := RaoForms.orbitPoly β (W (-1)) (W 0) i
  IsLieExponential M X (p * z⁻¹) →
  β.IsSymm → β.Nondegenerate → β.lieInvariant (RationalLie.Space M) →
  ((∃ Y, IsSl2Triple (Lie.cocharacterLieVector χ) X Y) ∨
    (X = 0 ∧ Lie.cocharacterLieVector χ = 0)) →
  Function.Injective i → LinearMap.range i = W 2 →
  (∀ q : Q, ∀ a b, β (q.val⁻¹ • a) (q.val⁻¹ • b) = β a b) →
  (∀ q : Q, B.conj q.val z = z) →
  IsCompact (K : Set (rationalPoints M)) → (∀ g, ∃ q : Q, ∃ k ∈ K, q.val * k = g) →
  ∃ E : (α → ℝ) → rationalPoints M, IsClosedEmbedding E ∧
    (∀ x, IsLieExponential M (i x) (E x)) ∧
    (∃ x₀, i x₀ = X ∧ E x₀ * z = p ∧ MvPolynomial.eval x₀ J ≠ 0) ∧
    let ξ := fun x => E x * z
    let σ := (dx.withDensity fun x => ENNReal.ofReal (Real.sqrt |MvPolynomial.eval x J|)).map ξ
    let ν := (dk.prod σ).map (fun t => B.conj t.1.val t.2)
    ν.Regular ∧ (∀ g, MeasurePreserving (B.conj g) ν ν) ∧
    ∀ (C : RealCentralizer τ p) (m : OrbitMeasure dm (neutralPoints C.i)),
      let h := (schemeCentralizer M τ p C.Z C.i C.represents).2.1
      let ρ := m.ν.map (cosetOrbit B p h)
      IsFiniteMeasureOnCompacts ρ ∧ (∃ c : ℝ, 0 < c ∧ ρ = ENNReal.ofReal c • ν.restrict S) ∧
        ∀ w : rationalPoints M →* ℂˣ, Continuous (fun x => (w x : ℂ)) →
          (∀ x, ‖(w x : ℂ)‖ = 1) → ∀ L : Set (rationalPoints M), IsCompact L →
          ∀ (f : rationalPoints M → ℂ) (b : ℝ), Continuous f → tsupport f ⊆ L →
            (∀ x, ‖f x‖ ≤ b) →
            let d := weightedOrbit B p h w f
            Integrable d m.ν ∧ (∫ q, ‖d q‖ ∂m.ν) ≤ ρ.real L * b

#check RealRaoOrbitStatement

end Langlands.Stabilization.Local.WeightedReal
