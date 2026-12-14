import Langlands.Representation.RealReductive.ZuckermanVermaAdmissible
import Langlands.Representation.RealReductive.CompactCartanKCasimirValue
import Langlands.Representation.RealReductive.CompactCartanSingularSimpleRoot

/-! # Cancellation of compact roots in the Verma cohomology multiplicity -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean HarishChandraPair RealReductiveGroup Module

section Differences

variable {M : Type*} [AddCommGroup M]

/-- The product of the difference operators `1 - shift a` for `a ∈ C`,
where `shift a` evaluates a function at `x - a`. -/
def rootDifferences (C : Finset M) (f : M → ℤ) (x : M) : ℤ :=
  ∑ S ∈ C.powerset, (-1 : ℤ) ^ S.card * f (x - ∑ a ∈ S, a)

variable [DecidableEq M] {a : M} {C : Finset M}

theorem rootDifferences_insert (ha : a ∉ C) (f : M → ℤ) (x : M) :
    rootDifferences (insert a C) f x = rootDifferences C f x - rootDifferences C f (x - a) := by
  unfold rootDifferences
  rw [Finset.sum_powerset_insert ha, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun S hS => ?_
  have h : a ∉ S := fun haS => ha (Finset.mem_powerset.mp hS haS)
  rw [Finset.card_insert_of_notMem h, Finset.sum_insert h, pow_succ, mul_neg_one,
    neg_mul, sub_add_eq_sub_sub]

private theorem alternatingPartitions_insert (ha : a ∉ C) (P : Set M) (x : M) :
    alternatingPartitions P (insert a C) x =
      alternatingPartitions P C x - alternatingPartitions P C (x + a) := by
  unfold alternatingPartitions
  rw [Finset.sum_powerset_insert ha, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun S hS => ?_
  have h : a ∉ S := fun haS => ha (Finset.mem_powerset.mp hS haS)
  rw [Finset.card_insert_of_notMem h, Finset.sum_insert h, pow_succ, mul_neg_one,
    neg_mul, add_assoc]

private theorem alternatingPartitions_union (P : Set M) (C D : Finset M) (hd : Disjoint C D)
    (x : M) : (-1 : ℤ) ^ C.card * alternatingPartitions P (C ∪ D) x =
    rootDifferences C (alternatingPartitions P D) (x + ∑ a ∈ C, a) := by
  induction C using Finset.induction_on generalizing x with
  | empty => simp [rootDifferences]
  | @insert a C ha ih =>
    obtain ⟨had, hcd⟩ := Finset.disjoint_insert_left.mp hd
    have hau : a ∉ C ∪ D := fun h => (Finset.mem_union.mp h).elim ha had
    rw [Finset.insert_union, alternatingPartitions_insert hau, Finset.card_insert_of_notMem ha,
      pow_succ, mul_neg_one, neg_mul, mul_sub, ih hcd x, ih hcd (x + a),
      rootDifferences_insert ha, Finset.sum_insert ha, ← add_assoc, add_right_comm x a,
      add_sub_cancel_right, neg_sub]

/-- The two signs of each root produce a degree sign, a shift by the total,
and a difference operator applied to the remaining partition function. -/
theorem alternatingPartitions_cancel {P : Set M} (p : M →+ ℝ) (hp : ∀ a ∈ P, 0 < p a)
    (hP : P.Finite) (C : Finset M) (hC : ↑C ⊆ P) (x : M) :
    (-1 : ℤ) ^ C.card * alternatingPartitions P (C ∪ C.image Neg.neg) x =
      rootDifferences C (fun y => Nat.card (Partitions (P \ ↑C) y)) (x + ∑ a ∈ C, a) := by
  have hd : Disjoint C (C.image Neg.neg) := by
    refine Finset.disjoint_left.mpr ?_
    intro a ha hneg
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hneg
    have h := hp _ (hC ha)
    rw [map_neg, neg_pos] at h
    exact (hp _ (hC hb)).not_ge h.le
  have hf : alternatingPartitions P (C.image Neg.neg) =
      fun y => (Nat.card (Partitions (P \ ↑C) y) : ℤ) := by
    funext y
    have hi : Function.Injective (Neg.neg : M → M) := neg_injective
    rw [alternatingPartitions, Finset.powerset_image,
      Finset.sum_image (Finset.image_injOn_powerset_of_injOn hi.injOn),
      ← partition_cancellation p hp hP C hC y]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [Finset.card_image_of_injective _ hi, Finset.sum_image hi.injOn, Finset.sum_neg_distrib,
      sub_eq_add_neg]
  rw [alternatingPartitions_union P C _ hd, hf]

end Differences

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (h𝔱 : R.IsCompactCartan 𝔱)
  {X₀ : 𝔱} (hX₀ : R.IsRegularElement 𝔱 X₀)
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : Δ = R.positiveRootsOf 𝔱 X₀) (lam : 𝔱 →ₗ[ℝ] ℂ)

local notation "W" => 𝔱 →ₗ[ℝ] ℂ
local notation "t" => R.complexCartanInK h𝔱
local notation "d" => R.compactCartanLowestVermaAction Δ X₀ lam
local notation "C" => R.compactPositiveRootsFinset h𝔱 (Exists.intro X₀ (And.intro hX₀ hΔ) : R.IsPositiveSystem 𝔱 Δ)

/-- At the number of compact positive roots, concentration gives a formula
using only partitions into noncompact positive roots. -/
theorem multiplicity_eq_rootDifferences (E : ModuleRep.{v,u,u} R.compactPair)
    [FiniteDimensional ℂ E.Space] {J : Type w} [Fintype J] (b : Basis J ℂ E.Space)
    (wt : J → 𝔱 →ₗ[ℝ] ℂ) (hb : ∀ j, b j ∈ R.compactCartanKWeightSpace h𝔱 E.lieAction (wt j))
    (hvan : ∀ i, i ≠ (C).card → Subsingleton (relativeLieAlgebraCohomology (homAction d E) t i)) :
    (finrank ℂ (E.groupAction.IntertwiningMap
      (lowestVermaModule R Δ X₀ lam t (C).card).groupAction) : ℤ) =
      ∑ j : J, rootDifferences C (fun y => blattnerPartitions (Δ \ R.compactPositiveRoots Δ) y)
        (wt j + rho (R.compactPositiveRoots Δ) - (lam + (rho Δ - rho (R.compactPositiveRoots Δ)))) := by
  classical
  have hP : R.IsPositiveSystem 𝔱 Δ := ⟨X₀, hX₀, hΔ⟩
  have hc : (↑C : Set W) = R.compactPositiveRoots Δ := Set.ext fun _ =>
    R.mem_compactPositiveRootsFinset h𝔱 hP
  have hall : (↑(C ∪ (C).image Neg.neg) : Set W) = {γ | R.IsCompactRoot 𝔱 γ} := by
    rw [Finset.coe_union, Finset.coe_image, hc]
    ext γ
    constructor
    · rintro (h | ⟨β, hβ, rfl⟩)
      · exact h.2
      · exact (R.isCompactRoot_neg_iff h𝔱 β).mpr hβ.2
    · intro h
      rcases R.mem_or_neg_mem_of_isPositiveSystem h𝔱 hP h.1 with hγ | hγ
      · exact Or.inl ⟨hγ, h⟩
      · exact Or.inr ⟨-γ, ⟨hγ, (R.isCompactRoot_neg_iff h𝔱 γ).mpr h⟩, neg_neg _⟩
  have h := signed_multiplicity_eq_partitions R h𝔱 hX₀ hΔ lam E b wt hb _ hvan _ hall
  have h' := congrArg (fun z : ℤ => (-1 : ℤ) ^ (C).card * z) h
  dsimp only at h'
  rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, Finset.mul_sum] at h'
  refine h'.trans (Finset.sum_congr rfl fun j _ => ?_)
  let p : (W) →+ ℝ := { toFun := fun γ => (γ X₀).im, map_zero' := rfl, map_add' _ _ := rfl }
  have hp : ∀ γ ∈ Δ, 0 < p γ := by rw [hΔ]; exact fun _ hγ => hγ.2
  have hfin : Δ.Finite := (R.positiveRootsFinset h𝔱 hP).finite_toSet.subset
    fun _ hγ => (R.mem_positiveRootsFinset h𝔱 hP).mpr hγ
  have hsub : ↑C ⊆ Δ := by rw [hc]; exact fun _ hγ => hγ.1
  rw [alternatingPartitions_cancel p hp hfin C hsub, hc,
    R.sum_compactPositiveRootsFinset_eq_two_rho h𝔱 hP, two_nsmul]
  apply congrArg (rootDifferences C (fun y => (blattnerPartitions (Δ \ R.compactPositiveRoots Δ) y : ℤ)))
  abel

end Langlands.RealReductive.Zuckerman
