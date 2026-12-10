import Langlands.Covering.CentralCoverConstantTermEvaluation
import Langlands.Global.AdelicRepresentationHeightExhaustion

/-! # A uniform height estimate for covering constant terms -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints RepresentationGrowth
open AdelicSubgroupPoints

variable {F : Type u} [Field F] [NumberField F]
  {G U : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffine U.X.left]
  (j : U ⟶ G) [IsClosedImmersion j.hom.hom.left]
  {E : Type v} [Group E] [TopologicalSpace E]
  {π : E →* AdelicGroupPoints F G} {σ : AdelicGroupPoints.rationalSubgroup F G →* E}
  {N : ℕ} (rho : MatrixRepresentation G (Fin N))

local notation "rad" => SubgroupFunctor.range j
local notation "A" => adelicPoints F G rad
local notation "Γ" => AdelicSubgroupPoints.rationalSubgroup F G rad
local notation "Q" => AdelicSubgroupPoints.RationalQuotient F G rad
local notation "ν" => normalizedRationalQuotientHaarMeasure F G rad
local notation "height" => adelicHeight F G rho

/-- Averaging over a compact rational radical quotient preserves a nonnegative
height exponent. The multiplier of the input bound is independent of the function. -/
def CoverConstantTermHeightBoundStatement : Prop :=
  CompactSpace Q → 0 < N →
  ∀ (lift : A →* E), IsUnipotentLift π σ A lift → ∀ r : ℝ, 0 ≤ r →
    ∃ B : ℝ, 0 < B ∧ ∀ (f : E → ℂ), IsLeftInvariantUnder σ.range f →
      ∀ C : ℝ, 0 ≤ C → (∀ x, ‖f x‖ ≤ C * height (π x) ^ r) →
        ∀ x, ‖coverSubgroupConstantTerm j lift f x‖ ≤ C * B * height (π x) ^ r

theorem coverConstantTermHeightBound :
    CoverConstantTermHeightBoundStatement (π := π) (σ := σ) j rho := by
  intro hQ hN lift hj r hr
  let closed : IsClosed (A : Set (AdelicGroupPoints F G)) := isClosed_adelicPoints_range F G j
  let : IsClosed (A : Set (AdelicGroupPoints F G)) := closed
  let : LocallyCompactSpace A := closed.locallyCompactSpace
  let := hQ
  let : BorelSpace Q := rationalQuotientBorelSpace F G rad
  let : IsProbabilityMeasure ν := normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G rad
  obtain ⟨S, hS, hRep⟩ := LeftCosetSpace.exists_isCompact_cover Γ
  obtain ⟨n, hn⟩ := exists_nat_adelicHeight_bound_of_isCompact F G rho hN
    (hS.image (continuous_subtype_val : Continuous ((↑) : A → AdelicGroupPoints F G)))
  let b : ℝ := 1 + n
  have hb : 0 < b := by positivity
  refine ⟨b ^ r, Real.rpow_pos_of_pos hb _, fun f hf C hC hBd x => ?_⟩
  let I := coverConstantTermIntegrand j hj hf x
  have hI : coverSubgroupConstantTerm j lift f x = ∫ y : Q, I y ∂ν :=
    integral_congr_ae (Filter.Eventually.of_forall fun y => congrArg I (Quotient.out_eq y))
  rw [hI]
  refine (norm_integral_le_of_norm_le_const
    (C := C * b ^ r * height (π x) ^ r) (Filter.Eventually.of_forall fun y => ?_)).trans_eq
    (by simp [Measure.real_def])
  obtain ⟨u, rfl⟩ := LeftCosetSpace.mk_surjective Γ y
  obtain ⟨δ, hδ, hu⟩ := hRep u
  rw [← LeftCosetSpace.mk_subgroup_mul Γ ⟨δ, hδ⟩ u]
  let a := δ * u
  change ‖f (lift a * x)‖ ≤ C * b ^ r * height (π x) ^ r
  have ha : height a.val ≤ b := (hn ⟨a, hu, rfl⟩).trans (by dsimp [b]; linarith)
  have h0 (g : AdelicGroupPoints F G) : 0 ≤ height g :=
    zero_le_one.trans (one_le_adelicHeight F G rho hN g)
  have hProd : height (π (lift a * x)) ≤ b * height (π x) := by
    rw [map_mul, hj.lift]
    exact (adelicHeight_mul_le F G rho hN _ _).trans (mul_le_mul_of_nonneg_right ha (h0 _))
  calc
    _ ≤ C * height (π (lift a * x)) ^ r := hBd _
    _ ≤ C * (b * height (π x)) ^ r :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (h0 _) hProd hr) hC
    _ = _ := by rw [Real.mul_rpow hb.le (h0 _), mul_assoc]

end Langlands.Covering.CentralCover
