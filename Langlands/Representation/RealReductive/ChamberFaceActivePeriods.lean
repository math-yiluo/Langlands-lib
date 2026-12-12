import Langlands.Analysis.HolomorphicSolutionContinuation
import Langlands.Representation.RealReductive.ChamberFaceLogarithmicCoordinates

/-! # Active periods of holomorphic face continuations -/

noncomputable section

set_option autoImplicit false

open Set
open Langlands.Analysis

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {I : Type u} [Fintype I]

local notation "Δ" => P.simpleRestrictedRoots
local notation "Axes" => I ⊕ Δ

variable (S : Set P.simpleRestrictedRoots)

/-- A logarithmic period in the active simple roots, extended by zero on the
central and complementary coordinates. -/
def chamberFaceActivePeriod : (S → ℤ) →+ (Axes → ℂ) where
  toFun n := (P.chamberFaceLogarithmicSplit S).symm (0, logarithmicPeriod n)
  map_zero' := by
    rw [logarithmicPeriod_zero]
    exact map_zero (P.chamberFaceLogarithmicSplit S).symm
  map_add' m n := by
    rw [logarithmicPeriod_add, ← map_add]
    congr 1
    exact Prod.ext (zero_add _).symm rfl

theorem chamberFaceLogarithmicSplit_add_activePeriod (z : Axes → ℂ) (n : S → ℤ) :
    P.chamberFaceLogarithmicSplit S (z + P.chamberFaceActivePeriod S n) =
      ((P.chamberFaceLogarithmicSplit S z).1,
        (P.chamberFaceLogarithmicSplit S z).2 + logarithmicPeriod n) := by
  rw [map_add]
  have h := (P.chamberFaceLogarithmicSplit (I := I) S).apply_symm_apply (0, logarithmicPeriod n)
  change P.chamberFaceLogarithmicSplit S z +
    P.chamberFaceLogarithmicSplit S ((P.chamberFaceLogarithmicSplit S).symm
      (0, logarithmicPeriod n)) = _
  rw [h]
  exact Prod.ext (add_zero _) rfl

theorem chamberFaceActivePeriod_coordinateExp (z : Axes → ℂ) (n : S → ℤ) :
    (fun j : Δ => Complex.exp ((z + P.chamberFaceActivePeriod (I := I) S n) (Sum.inr j))) =
      fun j : Δ => Complex.exp (z (Sum.inr j)) := by
  funext j
  have h := P.chamberFaceLogarithmicSplit_add_activePeriod S z n
  by_cases hj : j ∈ S
  · have hShift := congrArg (fun q => q.2 ⟨j, hj⟩) h
    change (z + P.chamberFaceActivePeriod (I := I) S n) (Sum.inr j) =
      ((P.chamberFaceLogarithmicSplit S z).2 + logarithmicPeriod n) ⟨j, hj⟩ at hShift
    rw [hShift]
    exact congrFun (coordinateExp_add_period (P.chamberFaceLogarithmicSplit S z).2 n) ⟨j, hj⟩
  · have hShift := congrArg (fun q => q.1 (Sum.inr (⟨j, hj⟩ : (Sᶜ : Set Δ)))) h
    change (z + P.chamberFaceActivePeriod (I := I) S n) (Sum.inr j) = z (Sum.inr j) at hShift
    rw [hShift]

theorem mapsTo_chamberFaceActivePeriod_complexLogarithmicChamber (n : S → ℤ) :
    MapsTo (fun z => z + P.chamberFaceActivePeriod S n)
      (P.complexLogarithmicChamber I) (P.complexLogarithmicChamber I) := by
  intro z hz
  refine P.mem_complexLogarithmicChamber.mpr fun j => ?_
  have hexp := congrFun (P.chamberFaceActivePeriod_coordinateExp S z n) j
  have hre := congrArg norm hexp
  simp only [Complex.norm_exp, Real.exp_eq_exp] at hre
  rw [hre]
  exact P.mem_complexLogarithmicChamber.mp hz j

theorem mapsTo_chamberFaceActivePeriod_chamberFaceGermTube
    {a : Axes → ℝ} {δ : ℝ} (hδ : 0 < δ) (n : S → ℤ) :
    MapsTo (fun z => z + P.chamberFaceActivePeriod S n)
      (P.chamberFaceGermTube S a δ) (P.chamberFaceGermTube S a δ) := by
  intro z hz
  have hmem := (P.mem_chamberFaceGermTube_iff_logarithmicSplit S hδ).mp hz
  rw [P.mem_chamberFaceGermTube_iff_logarithmicSplit S hδ,
    P.chamberFaceLogarithmicSplit_add_activePeriod S z n]
  exact ⟨hmem.1, mapsTo_logarithmicPeriod _ n hmem.2⟩

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The common chamber solution and its continuation on a fixed face tube. -/
abbrev chamberFaceContinuedSolutionSpace (a : Axes → ℝ) (δ : ℝ)
    (A : Axes → (Δ → ℂ) → E →L[ℂ] E) :=
  holomorphicSolutionContinuations (fun i z => A i (fun j => Complex.exp (z (Sum.inr j))))
    (P.complexLogarithmicChamber I) (P.chamberFaceGermTube S a δ)

/-- Active periods act simultaneously on the chamber functions and their
holomorphic continuations across the complementary walls. -/
def chamberFaceActivePeriodAction {a : Axes → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (A : Axes → (Δ → ℂ) → E →L[ℂ] E) :
    Multiplicative (S → ℤ) →* Module.End ℂ (P.chamberFaceContinuedSolutionSpace S a δ A) :=
  holomorphicSolutionContinuationPeriodAction (P.chamberFaceActivePeriod S)
    (P.mapsTo_chamberFaceActivePeriod_complexLogarithmicChamber S)
    (P.mapsTo_chamberFaceActivePeriod_chamberFaceGermTube S hδ)
    (fun n i z _ => congrArg (A i) (P.chamberFaceActivePeriod_coordinateExp S z n))

theorem finiteDimensional_chamberFaceContinuedSolutionSpace
    [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
    {a : Axes → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (ha : ∀ j ∈ S, a (Sum.inr j) < -P.chamberFaceDepth)
    (hn : ∀ j ∉ S, a (Sum.inr j) ≤ 0) {A : Axes → (Δ → ℂ) → E →L[ℂ] E}
    (hA : ∀ i, ContinuousOn (A i) {z | ‖z‖ < 1}) :
    FiniteDimensional ℂ (P.chamberFaceContinuedSolutionSpace S a δ A) := by
  obtain ⟨b, hb⟩ := P.exists_real_mem_chamberFaceOverlap hδ ha hn
  let Z : (Axes → ℂ) → Δ → ℂ := fun z j => Complex.exp (z (Sum.inr j))
  have hZ : Continuous Z :=
    continuous_pi fun j => Complex.continuous_exp.comp (continuous_apply (Sum.inr j))
  have hmap : MapsTo Z (P.complexLogarithmicChamber I) {z | ‖z‖ < 1} := by
    intro z hz
    refine (pi_norm_lt_iff zero_lt_one).mpr fun j => ?_
    change ‖Complex.exp (z (Sum.inr j))‖ < 1
    rw [Complex.norm_exp, ← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (P.mem_complexLogarithmicChamber.mp hz j)
  let : FiniteDimensional ℂ (restrictedHolomorphicSystemSolutions
      (fun i z => A i (Z z)) (P.complexLogarithmicChamber I)) :=
    finiteDimensional_restrictedHolomorphicSystemSolutions (P.convex_complexLogarithmicChamber I)
      (fun i => (hA i).comp hZ.continuousOn hmap) ⟨_, hb.1⟩
  exact finiteDimensional_holomorphicSolutionContinuations (P.isOpen_complexLogarithmicChamber I)
    (P.isOpen_chamberFaceGermTube S a δ) (P.convex_chamberFaceGermTube S a δ).isPreconnected ⟨_, hb⟩

end Langlands.RealReductive.ParabolicPair
