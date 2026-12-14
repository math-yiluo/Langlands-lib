import Langlands.Representation.RealReductive.CompactModuleAdmissibility
import Langlands.Representation.RealReductive.CompactCartanQuotientRootBasis
import Langlands.Representation.RealReductive.CompactCartanKWeightBasis
import Langlands.Representation.RealReductive.ZuckermanMultiplicityWeights
import Langlands.Representation.RealReductive.ZuckermanCentralCharacter

/-! # Admissibility and the partition sum for lowest Verma cohomology -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Langlands.Archimedean HarishChandraPair Langlands.Algebra.HarishChandra Module
open RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The alternating sum of partition counts for a shift by subsets of `C`. -/
def alternatingPartitions {M : Type*} [AddCommGroup M] (P : Set M) (C : Finset M) (x : M) : ℤ :=
  ∑ S ∈ C.powerset, (-1 : ℤ) ^ S.card * Nat.card (Partitions P (x + ∑ a ∈ S, a))

private theorem alternatingPartitions_eq {M I : Type*} [AddCommGroup M] [Fintype I]
    [DecidableEq I] (P : Set M) (C : Finset M) (x : M) (α : I → M)
    (hi : Function.Injective α) (hr : Set.range α = ↑C) :
    alternatingPartitions P C x =
      ∑ S : Finset I, (-1 : ℤ) ^ S.card * Nat.card (Partitions P (x + ∑ i ∈ S, α i)) := by
  classical
  have he : C = Finset.univ.image α := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, hr]
  rw [alternatingPartitions, he, Finset.powerset_image,
    Finset.sum_image (Finset.image_injOn_powerset_of_injOn hi.injOn), Finset.powerset_univ]
  simp only [Finset.card_image_of_injective _ hi, Finset.sum_image hi.injOn]

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (h𝔱 : R.IsCompactCartan 𝔱)
  {X₀ : 𝔱} (hX₀ : R.IsRegularElement 𝔱 X₀)
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hΔ : Δ = R.positiveRootsOf 𝔱 X₀) (lam : 𝔱 →ₗ[ℝ] ℂ)

local notation "W" => 𝔱 →ₗ[ℝ] ℂ
local notation "t" => R.complexCartanInK h𝔱
local notation "d" => R.compactCartanLowestVermaAction Δ X₀ lam
local notation "e" => R.compactWeightEquiv h𝔱

set_option maxHeartbeats 800000 in
include hX₀ hΔ in
private theorem verma_finite_weights (χ : t →ₗ[ℂ] ℂ) :
    FiniteDimensional ℂ (lieHomWeightSpace ((d).comp R.kAlgebra.incl) χ) := by
  obtain ⟨ψ, rfl⟩ := (e).surjective χ
  exact (R.compactCartanLowestVerma_restricted_weight_formula h𝔱 hX₀ hΔ lam ψ).1

variable (E : ModuleRep.{v,u,u} R.compactPair) [FiniteDimensional ℂ E.Space]
  {J : Type w} [Fintype J] (b : Basis J ℂ E.Space) (wt : J → 𝔱 →ₗ[ℝ] ℂ)
  (hb : ∀ j, b j ∈ R.compactCartanKWeightSpace h𝔱 E.lieAction (wt j))

omit [FiniteDimensional ℂ E.Space] [Fintype J] in
include hb in
private theorem weightBasis_apply (j : J) (X : t) :
    E.lieAction (X : R.kAlgebra) (b j) = e (wt j) X • b j := by
  have hx := hb j
  rw [← R.compactWeightEquiv_weightSpace, mem_lieHomWeightSpace] at hx
  exact hx X

include hX₀ in
/-- Finite Cartan weight spaces of the coefficient module suffice for admissibility. -/
theorem groupAction_admissible [ConnectedSpace G] {V : Type w} [AddCommGroup V] [Module ℂ V]
    (π : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
    (hfin : ∀ χ : t →ₗ[ℂ] ℂ, FiniteDimensional ℂ (lieHomWeightSpace (π.comp R.kAlgebra.incl) χ))
    (q : ℕ) : IsAdmissibleGKModule (groupAction π t q) := by
  have hg := isGKModule_induced q t (diagonal_rightAction π) (diagonal_rightLie π)
    R.compactPair (rightModule R V).isGKModule
  refine admissible_of_compact_tests (σ := groupAction π t q) hg ?_
  intro F hF
  have hd : R.IsKTypeDifferential F.groupAction F.lieAction :=
    ⟨F.isGKModule.2.1, F.isGKModule.2.2.1⟩
  obtain ⟨J, _, b, wt, hb⟩ := hd.exists_cartan_weightBasis h𝔱
  obtain ⟨n, a, α, -, -, ha⟩ := R.exists_compactQuotientRootBasis h𝔱 X₀ hX₀
  have h := hom_weight_formula (π.comp R.kAlgebra.incl) F.lieAction t b (fun j => e (wt j))
    (weightBasis_apply R h𝔱 F b wt hb) hfin
  have hc := cochain_weight_formula (homAction π F) t q a (fun i => e (α i)) ha (fun χ => (h χ).1)
  exact finite_compactIntertwiners π F t q hc.1

set_option maxHeartbeats 800000 in
include hX₀ hΔ in
/-- All degrees of the lowest Verma construction are admissible, without a
concentration or dominance assumption. -/
theorem lowestVermaModule_admissible [ConnectedSpace G] (q : ℕ) :
    IsAdmissibleGKModule (lowestVermaModule R Δ X₀ lam t q).groupAction := by
  exact groupAction_admissible R h𝔱 hX₀ d (verma_finite_weights R h𝔱 hX₀ hΔ lam) q

set_option maxHeartbeats 800000 in
include hX₀ hΔ hb in
/-- Given concentration for a test module, its signed multiplicity is an alternating
sum of partition counts over all compact roots, summed over its weight basis. -/
theorem signed_multiplicity_eq_partitions (q : ℕ)
    (hvan : ∀ i, i ≠ q → Subsingleton (relativeLieAlgebraCohomology (homAction d E) t i))
    (C : Finset W) (hC : (↑C : Set W) = {γ | R.IsCompactRoot 𝔱 γ}) :
    (-1 : ℤ) ^ q * finrank ℂ (E.groupAction.IntertwiningMap
      (lowestVermaModule R Δ X₀ lam t q).groupAction) =
        ∑ j : J, alternatingPartitions Δ C (wt j - (lam + rho Δ)) := by
  obtain ⟨n, a, α, hi, hr, ha⟩ := R.exists_compactQuotientRootBasis h𝔱 X₀ hX₀
  refine (signed_multiplicity_eq_weights d E t a (fun i => e (α i)) b (fun j => e (wt j))
    ha (weightBasis_apply R h𝔱 E b wt hb) (verma_finite_weights R h𝔱 hX₀ hΔ lam) q hvan).2.trans ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [alternatingPartitions_eq _ C _ α hi (hr.trans hC.symm)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [← map_sum, ← map_add,
    (R.compactCartanLowestVerma_restricted_weight_formula h𝔱 hX₀ hΔ lam _).2,
    add_comm (∑ i ∈ S, α i), add_sub_right_comm]
  rfl

end Langlands.RealReductive.Zuckerman
