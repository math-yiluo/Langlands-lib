import Langlands.Representation.RealReductive.CompactCartanKIntegrate
import Langlands.Representation.RealReductive.CompactHighestInduction
import Langlands.Representation.RealReductive.CompactCartanFiniteHighestWeight
import Langlands.Representation.RealReductive.CompactCartanFullIrreducibleHighestWeight
import Langlands.Representation.RealReductive.CompactNumeratorCharacter

/-! # Compact highest weight tests -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.Archimedean HarishChandraPair Langlands.Algebra Langlands.Algebra.HarishChandra
open private compactNumerator_upper from Langlands.Representation.RealReductive.CompactNumeratorCharacter
open private rootPairing_self_pos from Langlands.Representation.RealReductive.CompactCartanRhoDominance

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (ht : R.IsCompactCartan 𝔱)
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hd : R.IsPositiveSystem 𝔱 Δ) {ν : 𝔱 →ₗ[ℝ] ℂ}
  {V : Type w} [AddCommGroup V] [Module ℂ V]
  {d : R.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V} {σ : Representation ℂ R.maximalCompact V}

/-- The restriction of a compact Lie algebra representation to a cyclic submodule. -/
def cyclicCompactAction (d : R.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) (x : V) :
    R.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (cyclicLieSubmodule d x) :=
  restrictLieAction d _ fun Y _ => cyclicLieSubmodule_stable d x Y

variable [ConnectedSpace G]

include hd in
/-- A finite-dimensional module of the compact pair with irreducible differential
and prescribed dominant integral highest weight. -/
theorem exists_compactHighestTest (hν : R.IsCompactCartanDominantIntegralWeight 𝔱 Δ ν) :
    ∃ (E : ModuleRep.{v,u,u} R.compactPair), FiniteDimensional ℂ E.Space ∧
      IsIrreducibleLieRepresentation E.lieAction ∧
      ∃ x : E.Space, x ≠ 0 ∧ x ∈ R.compactCartanKHighestWeightSpace ht Δ E.lieAction ν := by
  obtain ⟨M, _, _, _, a, x, hx, hw⟩ :=
    R.exists_finiteDimensional_compactCartanHighestWeightModule ht hd hν
  let C := cyclicLieSubmodule a x
  let c := R.cyclicCompactAction a x
  let y : C := ⟨x, mem_cyclicLieSubmodule a x⟩
  have hy : y ≠ 0 := fun h => hx (congrArg Subtype.val h)
  have hw' : y ∈ R.compactCartanKHighestWeightSpace ht Δ c ν := by
    obtain ⟨h1, h2⟩ := (R.mem_compactCartanKHighestWeightSpace ht).mp hw
    exact (R.mem_compactCartanKHighestWeightSpace ht).mpr
      ⟨fun Y => Subtype.ext (h1 Y), fun α ha Y hY => Subtype.ext (h2 α ha Y hY)⟩
  have hcyc : cyclicLieSubmodule c y = ⊤ := by
    refine top_unique fun z _ => ?_
    obtain ⟨b, hb⟩ := z.property
    exact ⟨b, Subtype.ext ((lift_apply_map_of_intertwines c a C.subtype
      (fun _ _ => rfl) b y).trans hb)⟩
  obtain ⟨F, _, _, _, D, p, _, hp, hpy, hgen, hi⟩ :=
    exists_simple_cyclicLieQuotient.{u,u,u} c hy hcyc
  have hwF := R.map_mem_compactCartanKHighestWeightSpace_of_intertwines ht hp hw'
  have hm := (R.mem_compactCartanKWeightSpace_iff_complex ht).mpr
    ((R.mem_compactCartanKHighestWeightSpace ht).mp hwF).1
  obtain ⟨ρ, hρ⟩ := R.exists_compactPair_of_weight ht hν.2 hm hgen
  exact ⟨⟨F, ρ, D, hρ⟩, inferInstance,
    ⟨⟨p y, 0, hpy⟩, hi⟩, p y, hpy, hwF⟩

include hd in
/-- Reflection invariance of weight multiplicities and the highest weight bound
force dominance. The group action supplies analytic integrality. -/
theorem dominantIntegral_of_compactHighest [FiniteDimensional ℂ V]
    (hσ : R.IsKTypeDifferential σ d) (hi : IsIrreducibleLieRepresentation d)
    (hn : R.compactCartanKHighestWeightSpace ht Δ d ν ≠ ⊥) :
    R.IsCompactCartanDominantIntegralWeight 𝔱 Δ ν := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hn
  have hw : R.compactCartanKWeightSpace ht d ν ≠ ⊥ :=
    (Submodule.ne_bot_iff _).mpr ⟨x, (R.mem_compactCartanKWeightSpace_iff_complex ht).mpr
      ((R.mem_compactCartanKHighestWeightSpace ht).mp hx).1, hx0⟩
  refine ⟨?_, hσ.isAnalyticallyIntegral_of_weight ht hw⟩
  obtain ⟨I, _, b, wt, hb⟩ := R.exists_compactNumerator_basis ht hd hi
  obtain ⟨X, _, he⟩ := id hd
  let p : (𝔱 →ₗ[ℝ] ℂ) →ₗ[ℝ] ℝ := Complex.imLm ∘ₗ LinearMap.applyₗ X
  have hp (α) (ha : α ∈ R.compactPositiveRootsFinset ht hd) : 0 < p α :=
    (he ▸ ((R.mem_compactPositiveRootsFinset ht hd).mp ha).1).2
  intro α ha
  have h := compactNumerator_upper R ht hd b wt hb hi p hp hn (R.compactCartanReflectWeight α ν)
  have hle : p (R.compactCartanReflectWeight α ν) ≤ p ν := by
    apply h
    rw [R.compactNumerator_coeff ht b wt hb, Ne, Nat.cast_eq_zero,
      R.finrank_compactCartanKWeightSpace_reflect ht hσ ha.2, Submodule.finrank_eq_zero]
    exact hw
  rw [R.compactCartanReflectWeight_apply, map_sub, map_smul, smul_eq_mul,
    sub_le_self_iff, R.compactCartanCorootEvaluation_apply] at hle
  exact nonneg_of_mul_nonneg_right
    (nonneg_of_mul_nonneg_left hle (hp α ((R.mem_compactPositiveRootsFinset ht hd).mpr ha)))
    (div_pos (by norm_num) (rootPairing_self_pos R ht ha.2.1))

include hd in
/-- A locally finite compact representation with compatible differential has no
highest vectors of weights outside the dominant integral set. -/
theorem compactHighest_eq_bot_of_not_dominantIntegral (hσ : R.IsKTypeDifferential σ d)
    (hf : ∀ x, FiniteVectors.IsFiniteVector σ x)
    (hν : ¬ R.IsCompactCartanDominantIntegralWeight 𝔱 Δ ν) :
    R.compactCartanKHighestWeightSpace ht Δ d ν = ⊥ := by
  refine bot_unique (compactHighest_le_of_simple ht hσ hf _ ?_)
  intro S _ hi x hx
  have hz : R.compactCartanKHighestWeightSpace ht Δ (hσ.subaction S) ν = ⊥ :=
    Classical.byContradiction fun hn => hν (R.dominantIntegral_of_compactHighest ht hd (hσ.subaction_spec S) hi hn)
  rw [hz, Submodule.mem_bot] at hx
  simp [hx]

end Langlands.RealReductive.RealReductiveGroup
