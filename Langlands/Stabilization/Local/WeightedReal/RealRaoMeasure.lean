import Langlands.Stabilization.Local.WeightedReal.Equisingular
import Langlands.Endoscopy.Weighted.RaoFormsProof
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # The determinant measure on a real Rao slice -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open Langlands.GroupScheme Langlands.Endoscopy SimultaneousTransfer Langlands.QuotientIntegration
open Langlands.Endoscopy.Weighted.Unramified
open scoped CategoryTheory.MonObj ENNReal SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

/-- Construct a modular-covariant determinant measure and identify the
neutral quotient measure on a real orbit meeting the slice in an open piece. -/
def RealRaoMeasureStatement
    {M : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffine M.X.left]
    [LocallyOfFiniteType M.X.hom] (τ : M ≅ M) (p : rationalPoints M)
    {P : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
    [LocallyCompactSpace P] [SecondCountableTopology P] [MeasurableSpace P] [BorelSpace P]
    (j : P →* rationalPoints M) (K : Subgroup (rationalPoints M))
    {α : Type} [Fintype α] (ξ : (α → ℝ) → rationalPoints M) (x₀ : α → ℝ)
    {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
    (β : LinearMap.BilinForm ℝ 𝔤) (U 𝔭 : Submodule ℝ 𝔤) (i : (α → ℝ) →ₗ[ℝ] 𝔤)
    (dm : Measure (rationalPoints M)) [dm.IsHaarMeasure] [dm.IsMulRightInvariant]
    (dk : Measure K) [dk.IsHaarMeasure] (dx : Measure (α → ℝ)) [dx.IsAddHaarMeasure] : Prop :=
  let B := rationalTwist τ
  let S := Set.range fun g => B.conj g p
  let J := RaoForms.orbitPoly β U 𝔭 i
  let W := fun x => ENNReal.ofReal (Real.sqrt |MvPolynomial.eval x J|)
  let σ := (dx.withDensity W).map ξ
  let ν := (dk.prod σ).map (fun t => B.conj t.1.val t.2)
  IsClosedEmbedding j → IsCompact (K : Set (rationalPoints M)) →
  (∀ g, ∃ q : P, ∃ k ∈ K, j q * k = g) →
  IsProperMap ξ → (∀ᶠ x in 𝓝 x₀, ξ x ∈ S) →
  β.IsSymm → β.Nondegenerate → β.lieInvariant 𝔤 → Function.Injective i →
  LinearMap.range i = β.orthogonal U → LinearMap.range i ≤ 𝔭 → 𝔭 ≤ U →
  (∀ a ∈ 𝔭, ∀ b ∈ U, ⁅a, b⁆ ∈ U) →
  (fun a => ⁅i x₀, a⁆) '' (U : Set 𝔤) = β.orthogonal 𝔭 →
  (∀ q : P, ∃ (A : 𝔤 ≃ₗ⁅ℝ⁆ 𝔤) (R : 𝔭 ≃ₗ[ℝ] 𝔭) (T : (α → ℝ) ≃ₗ[ℝ] (α → ℝ)),
    (∀ a b, β (A a) (A b) = β a b) ∧ Set.MapsTo A U U ∧
    (∀ a : 𝔭, (R a).val = A a.val) ∧ (∀ x, i (T x) = A (i x)) ∧
    (Measure.modularCharacter q : ℝ) = |LinearMap.det R.toLinearMap|⁻¹ ∧
    ∀ x, ξ (T x) = B.conj (j q) (ξ x)) →
  MvPolynomial.eval x₀ J ≠ 0 ∧ IsFiniteMeasureOnCompacts σ ∧ σ S ≠ 0 ∧
    (∀ q, σ.map (B.conj (j q)) = (Measure.modularCharacter q : ℝ≥0∞) • σ) ∧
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

#check RealRaoMeasureStatement

end Langlands.Stabilization.Local.WeightedReal
