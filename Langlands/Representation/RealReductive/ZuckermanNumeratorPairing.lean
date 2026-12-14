import Langlands.Representation.RealReductive.ZuckermanCompactCancellation
import Langlands.Representation.RealReductive.CompactNumeratorAlgebra

/-! # Pairing a compact numerator with a partition function -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open AddMonoidAlgebra FormalCharacter

variable {W : Type*} [AddCommGroup W]

/-- Linearly evaluate the monomial of weight `μ` by the integer `f (μ + x)`. -/
def numeratorPairing (f : W → ℤ) (x : W) : AddMonoidAlgebra ℂ W →ₗ[ℂ] ℂ where
  toFun g := Finsupp.linearCombination ℂ (fun μ => (f (μ + x) : ℂ)) g.coeff
  map_add' _ _ := by rw [coeff_add, map_add]
  map_smul' _ _ := by rw [coeff_smul, map_smul]; rfl

@[simp] theorem numeratorPairing_single (f : W → ℤ) (x μ : W) (c : ℂ) :
    numeratorPairing f x (single μ c) = c * (f (μ + x) : ℂ) := by
  simp [numeratorPairing, Finsupp.linearCombination_single]

/-- Each denominator factor supplies one difference of the partition function. -/
theorem numeratorPairing_denom_single (f : W → ℤ) (x : W) (C : Finset W) (μ : W) :
    numeratorPairing f x (denom C * single μ 1) = (rootDifferences C f (μ + x) : ℂ) := by
  classical
  induction C using Finset.induction_on generalizing μ with
  | empty => simp [denom, rootDifferences]
  | @insert a C ha ih =>
    have he : denom (insert a C) = denom C * (1 - single (-a) 1) := by
      rw [denom, Finset.prod_insert ha, mul_comm, denom]
    rw [he, mul_assoc, sub_mul, one_mul, single_mul_single, one_mul, mul_sub,
      map_sub, ih, ih, rootDifferences_insert ha, Int.cast_sub,
      show -a + μ + x = μ + x - a by abel]

variable {I H : Type*} [Fintype I]

/-- Pairing the compact denominator times a character counts each weight
according to its multiplicity in a weight basis. -/
theorem numeratorPairing_denom_charSum (f : W → ℤ) (x : W) (C : Finset W) (wt : I → W) :
    numeratorPairing f x (denom C * charSum wt) =
      ((∑ i, rootDifferences C f (wt i + x) : ℤ) : ℂ) := by
  simp only [charSum, Finset.mul_sum, map_sum, numeratorPairing_denom_single, Int.cast_sum]

/-- Evaluating a finite signed orbit expansion converts compact differences
of the weight sum into a signed sum of the unmodified counts. -/
theorem sum_rootDifferences_of_orbit [Fintype H] (C : Finset W) (wt : I → W)
    (r : W) (orbit : H → W) (sgn : H → ℤ)
    (he : denom C * charSum wt = ∑ s, single (orbit s - r) (sgn s : ℂ))
    (f : W → ℤ) (y : W) :
    ∑ i, rootDifferences C f (wt i + r - y) = ∑ᶠ s, sgn s * f (orbit s - y) := by
  have h := congrArg (numeratorPairing f (r - y)) he
  rw [numeratorPairing_denom_charSum, map_sum] at h
  simp only [← add_sub_assoc, numeratorPairing_single, sub_add_cancel] at h
  rw [finsum_eq_sum_of_fintype]
  apply Int.cast_injective (α := ℂ)
  simpa only [Int.cast_sum, Int.cast_mul] using h

open Langlands.Archimedean HarishChandraPair RealReductiveGroup Module

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (h𝔱 : R.IsCompactCartan 𝔱)
  {X₀ : 𝔱} (hX₀ : R.IsRegularElement 𝔱 X₀)
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : Δ = R.positiveRootsOf 𝔱 X₀) (lam : 𝔱 →ₗ[ℝ] ℂ)

local notation "t" => R.complexCartanInK h𝔱
local notation "d" => R.compactCartanLowestVermaAction Δ X₀ lam
local notation "C" => R.compactPositiveRootsFinset h𝔱 (Exists.intro X₀ (And.intro hX₀ hΔ) : R.IsPositiveSystem 𝔱 Δ)
local notation "r" => rho (R.compactPositiveRoots Δ)

/-- The compact intertwiner version of the Blattner sum, assuming concentration
and a formal Weyl numerator for the test module. -/
theorem multiplicity_eq_orbit_sum (E : ModuleRep.{v,u,u} R.compactPair)
    [FiniteDimensional ℂ E.Space] {J : Type w} [Fintype J] (b : Basis J ℂ E.Space)
    (wt : J → 𝔱 →ₗ[ℝ] ℂ) (hb : ∀ j, b j ∈ R.compactCartanKWeightSpace h𝔱 E.lieAction (wt j))
    (hvan : ∀ i, i ≠ (C).card → Subsingleton (relativeLieAlgebraCohomology (homAction d E) t i))
    [Fintype (R.compactWeylGroup 𝔱)] (orbit : R.compactWeylGroup 𝔱 → 𝔱 →ₗ[ℝ] ℂ)
    (sgn : R.compactWeylGroup 𝔱 → ℤ)
    (he : denom C * charSum wt = ∑ s, single (orbit s - r) (sgn s : ℂ)) :
    (finrank ℂ (E.groupAction.IntertwiningMap
      (lowestVermaModule R Δ X₀ lam t (C).card).groupAction) : ℤ) =
      ∑ᶠ s, sgn s * (blattnerPartitions (Δ \ R.compactPositiveRoots Δ)
        (orbit s - (lam + (rho Δ - r))) : ℤ) :=
  (multiplicity_eq_rootDifferences R h𝔱 hX₀ hΔ lam E b wt hb hvan).trans
    (sum_rootDifferences_of_orbit C wt r orbit sgn he
      (fun y => blattnerPartitions (Δ \ R.compactPositiveRoots Δ) y) (lam + (rho Δ - r)))

end Langlands.RealReductive.Zuckerman
