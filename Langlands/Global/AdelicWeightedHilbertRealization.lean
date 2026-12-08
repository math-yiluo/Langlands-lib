import Langlands.Global.AdelicWeightedSmoothingOperator
import Langlands.MeasureTheory.Function.L2MeasurableRealization
import Mathlib.LinearAlgebra.Dimension.LinearMap

/-! # Measurable realizations of the weighted automorphic Hilbert space -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.Global.WeightedSiegel

open AdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine P.X.left]
  [LocallyOfFiniteType G.X.hom]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)

local notation "A" => AdelicGroupPoints F G
local notation "X" => RationalQuotient F G
local notation "πG" => LeftCosetSpace.mk (rationalSubgroup F G)

/-- The actual ambient weighted integral agrees with the squared integral on the rational
quotient for the pushforward weighted measure. -/
theorem chamberSquareIntegral_eq_automorphic (ell : RealCharacterDual F P → ℝ)
    (hell : Continuous ell) (S : Set (RealCharacterDual F P)) (hS : @MeasurableSet _ (borel _) S)
    {f : X → ℂ} (hf : Measurable f) :
    chamberSquareIntegral hK ell S (f ∘ πG) =
      ∫⁻ x, ‖f x‖ₑ ^ (2 : ℕ) ∂automorphicMeasure F p hK ell (domainHeight F p hK ⁻¹' S) := by
  rw [automorphicMeasure, lintegral_map (hf.enorm.pow_const _) (continuous_toAutomorphic F p).measurable]
  exact (lintegral_domainMeasure_eq_chamberDensity F p hK ell hell S hS
    ((hf.comp (continuous_toAutomorphic F p).measurable).enorm.pow_const _)).symm

/-- The weighted Hilbert space has a linear measurable realization by rational-invariant
functions. Domination of the enlarged quotient measure gives the enlarged chamber norm bound. -/
def WeightedHilbertRealizationStatement : Prop :=
  ∀ (ell : RealCharacterDual F P → ℝ), Continuous ell →
  ∀ (S₀ : Set (RealCharacterDual F P)),
  let T₀ := domainHeight F p hK ⁻¹' S₀
  let ν₀ := automorphicMeasure F p hK ell T₀
  let B := HilbertSpace F p hK ell T₀
  ∃ s : B →ₗ[ℂ] (X → ℂ), ∃ rep : B →ₗ[ℂ] (A → ℂ),
    (∀ v, Measurable (s v) ∧ (s v) =ᵐ[ν₀] v) ∧
    (∀ v, rep v = s v ∘ πG) ∧
    (∀ v, Measurable (rep v)) ∧
    (∀ v (q : rationalSubgroup F G) x, rep v (q.val * x) = rep v x) ∧
    ∀ (S : Set (RealCharacterDual F P)), @MeasurableSet _ (borel _) S →
    ∀ C : ℝ, 0 ≤ C →
    automorphicMeasure F p hK ell (domainHeight F p hK ⁻¹' S) ≤ ENNReal.ofReal C • ν₀ →
    ∀ v, chamberSquareIntegral hK ell S (rep v) < ∞ ∧
      Real.sqrt (chamberSquareIntegral hK ell S (rep v)).toReal ≤ Real.sqrt C * ‖v‖

theorem weightedHilbertRealization : WeightedHilbertRealizationStatement hK := by
  intro ell hell S₀ T₀ ν₀ B
  obtain ⟨s, hs⟩ := Langlands.exists_measurableLp_section ν₀
  let rep : B →ₗ[ℂ] (A → ℂ) :=
    ((RationalInvariantFunctions F G).subtype.comp (quotientLinearEquiv F G).toLinearMap).comp s
  have hrep (v : B) : rep v = s v ∘ πG := rfl
  refine ⟨s, rep, hs, hrep, fun v => (hs v).1.comp (LeftCosetSpace.measurable_mk _), ?_, ?_⟩
  · intro v q x
    change s v (πG (q.val * x)) = s v (πG x)
    rw [LeftCosetSpace.mk_subgroup_mul]
  intro S hS C hC hdom v
  rw [hrep, chamberSquareIntegral_eq_automorphic hK ell hell S hS (hs v).1]
  exact Langlands.squareIntegral_le_of_measure_le_smul hC hdom (hs v).2

end Langlands.Global.WeightedSiegel
