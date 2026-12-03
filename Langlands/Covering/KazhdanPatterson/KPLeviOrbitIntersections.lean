import Langlands.Covering.KazhdanPatterson.KPLeviDoubleCosets
import Langlands.Covering.KazhdanPatterson.KPUnipotentLiftConjugation
import Langlands.Representation.Aubert.General.RestrictedLeviTopology

/-! # Intersections for minimal permutations in the covered Levi -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (permutation)
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open Aubert.General (subgroupOfToAmbient)

attribute [local instance] trivialCoefficientAction

universe u

section Conjugacy

variable {F : Type u} [Field F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  {I J : Finset (Fin (r - 1))} {g : σ.Extension}

/-- Conjugacy of the full Levi preimages is equivalent to conjugacy of the linear Levis. -/
theorem kpLevi_conjugation_iff :
    (∀ x : σ.Extension, x ∈ kpStandardLevi σ J ↔ g⁻¹ * x * g ∈ kpStandardLevi σ I) ↔
    (∀ x : GeneralLinear r F, x ∈ (kpRootShape r J).leviSubgroup F ↔
      (projection σ g)⁻¹ * x * projection σ g ∈ (kpRootShape r I).leviSubgroup F) := by
  constructor
  · intro h x
    obtain ⟨y, rfl⟩ := projection_surjective σ x
    simpa only [mem_kpStandardLevi, map_mul, map_inv] using h y
  · intro h x
    simpa only [mem_kpStandardLevi, map_mul, map_inv] using h (projection σ x)

/-- In the surviving case the lifted permutation conjugates the source Levi onto the
standard Levi with roots `conjugateRoots I w`. -/
theorem kpLeviRepresentative_conjugation {K : Finset (Fin (r - 1))}
    (w : KPLeviMinimalReps I J K) (hs : BlocksInto I J w.val) (x : σ.Extension) :
    x ∈ kpStandardLevi σ (conjugateRoots I w.val) ↔
      (kpPermutationLift σ w.val)⁻¹ * x * kpPermutationLift σ w.val ∈ kpStandardLevi σ I := by
  simpa only [mem_kpStandardLevi, map_mul, map_inv, projection_kpPermutationLift] using
    mem_conjugateRoots_levi_iff w.2.1 hs (projection σ x)

end Conjugacy

section Radicals

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- Projection of a lifted radical element lies in the linear radical. -/
theorem projection_mem_kpUnipotent {I : Finset (Fin (r - 1))} {x : σ.Extension}
    (hx : x ∈ kpStandardUnipotent σ D hn I) :
    projection σ x ∈ (kpRootShape r I).unipotentSubgroup F := by
  obtain ⟨u, hu, rfl⟩ := (mem_kpStandardUnipotent_iff σ hn D I x).mp hx
  rwa [projection_kpUpperUnipotentLift]

variable {I J K : Finset (Fin (r - 1))}

local notation "P" I:max => kpStandardParabolic σ I
local notation "M" I:max => kpStandardLevi σ I
local notation "U" I:max => kpStandardUnipotent σ D hn I

/-- Taking the Levi component in `P̃_J ∩ M̃_K` preserves the condition of belonging to
`w (P̃_I ∩ M̃_K) w⁻¹`. -/
theorem kpLeviRepresentative_projection_mem (hJK : J ⊆ K) (w : KPLeviMinimalReps I J K)
    (q : (P J).subgroupOf (M K))
    (hq : (kpLeviRepresentative σ I J K w)⁻¹ * q.val * kpLeviRepresentative σ I J K w ∈
      (P I).subgroupOf (M K)) :
    (kpLeviRepresentative σ I J K w)⁻¹ *
      ((kpStandard_isSemidirectDecomposition_of_subset σ D hn hJK).projection q).val *
        kpLeviRepresentative σ I J K w ∈ (P I).subgroupOf (M K) := by
  let d := kpStandard_isSemidirectDecomposition_of_subset σ D hn hJK
  let m := d.projection q
  have hu : (m.val⁻¹ * q.val : M K) ∈ (U J).subgroupOf (M K) :=
    d.projection_inv_mul_mem q
  have hu' := projection_mem_kpUnipotent σ D hn
    (show m.val.val⁻¹ * q.val.val ∈ U J from hu)
  have hm : projection σ m.val.val ∈ (kpRootShape r J).leviSubgroup F := m.2
  change projection σ ((kpPermutationLift σ w.val)⁻¹ * q.val.val *
    kpPermutationLift σ w.val) ∈ (kpRootShape r I).parabolic F at hq
  change projection σ ((kpPermutationLift σ w.val)⁻¹ * m.val.val *
    kpPermutationLift σ w.val) ∈ (kpRootShape r I).parabolic F
  simp only [map_mul, map_inv, projection_kpPermutationLift] at hq ⊢
  apply conj_levi_mem_parabolic_of_mul I J w.val hm hu'
  simpa only [map_mul, map_inv, mul_inv_cancel_left] using hq

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The survivor's parabolic intersection inside the target Levi is standard. -/
theorem kpLeviRepresentative_parabolic_iff (w : KPLeviMinimalReps I J K)
    (hs : BlocksInto I J w.val) (l : (M J).subgroupOf (M K)) :
    l ∈ ((P (conjugateRoots I w.val)).subgroupOf (M J)).comap
        (subgroupOfToAmbient (M J) (M K)) ↔
      (kpLeviRepresentative σ I J K w)⁻¹ * l.val * kpLeviRepresentative σ I J K w ∈
        (P I).subgroupOf (M K) := by
  change projection σ l.val.val ∈ (kpRootShape r (conjugateRoots I w.val)).parabolic F ↔
    projection σ ((kpPermutationLift σ w.val)⁻¹ * l.val.val * kpPermutationLift σ w.val) ∈
      (kpRootShape r I).parabolic F
  simp only [map_mul, map_inv, projection_kpPermutationLift]
  exact (conj_mem_parabolic_iff_of_levi w.2.1 hs l.2).symm

/-- For a surviving permutation the part of the target radical in the orbit stabilizer
conjugates into the inducing radical. -/
theorem kpLeviRepresentative_conj_radical (w : KPLeviMinimalReps I J K)
    (hs : BlocksInto I J w.val) (x : M K) (hx : x ∈ (U J).subgroupOf (M K))
    (hP : (kpLeviRepresentative σ I J K w)⁻¹ * x * kpLeviRepresentative σ I J K w ∈
      (P I).subgroupOf (M K)) :
    (kpLeviRepresentative σ I J K w)⁻¹ * x * kpLeviRepresentative σ I J K w ∈
      (U I).subgroupOf (M K) := by
  change projection σ ((kpPermutationLift σ w.val)⁻¹ * x.val * kpPermutationLift σ w.val) ∈
    (kpRootShape r I).parabolic F at hP
  simp only [map_mul, map_inv, projection_kpPermutationLift] at hP
  change (kpPermutationLift σ w.val)⁻¹ * x.val * kpPermutationLift σ w.val ∈ U I
  suffices h : (kpPermutationLift σ w.val)⁻¹ * x.val * (kpPermutationLift σ w.val)⁻¹⁻¹ ∈ U I by
    simpa only [inv_inv] using h
  apply conj_mem_kpStandardUnipotent σ hn D hx
  simp only [map_inv, inv_inv, projection_kpPermutationLift]
  exact conj_mem_unipotent_of_unipotent hs (projection_mem_kpUnipotent σ D hn hx) hP

/-- The radical of the survivor's parabolic in the target Levi conjugates into the
inducing radical. -/
theorem kpLeviRepresentative_conj_conjugateRoots (w : KPLeviMinimalReps I J K)
    (hs : BlocksInto I J w.val) (x : (M J).subgroupOf (M K))
    (hx : x.val.val ∈ U (conjugateRoots I w.val)) :
    (kpLeviRepresentative σ I J K w)⁻¹ * x.val * kpLeviRepresentative σ I J K w ∈
      (U I).subgroupOf (M K) := by
  change (kpPermutationLift σ w.val)⁻¹ * x.val.val * kpPermutationLift σ w.val ∈ U I
  suffices h : (kpPermutationLift σ w.val)⁻¹ * x.val.val * (kpPermutationLift σ w.val)⁻¹⁻¹ ∈ U I by
    simpa only [inv_inv] using h
  apply conj_mem_kpStandardUnipotent σ hn D hx
  simp only [map_inv, inv_inv, projection_kpPermutationLift]
  exact conj_mem_unipotent_of_conjugateRoots w.2.1 hs (projection_mem_kpUnipotent σ D hn hx) x.2

/-- The vanishing radical in the inducing Levi conjugates into the target radical. -/
theorem kpLeviRepresentative_conj_vanishingRoots (w : KPLeviMinimalReps I J K)
    (x : M K) (hx : x.val ∈ U (vanishingRoots I J w.val)) (hxI : x.val ∈ M I) :
    kpLeviRepresentative σ I J K w * x * (kpLeviRepresentative σ I J K w)⁻¹ ∈
      (U J).subgroupOf (M K) := by
  change kpPermutationLift σ w.val * x.val * (kpPermutationLift σ w.val)⁻¹ ∈ U J
  apply conj_mem_kpStandardUnipotent σ hn D hx
  rw [projection_kpPermutationLift]
  exact conj_mem_unipotent_of_vanishingRoots w.2.1 (projection_mem_kpUnipotent σ D hn hx) hxI

end Radicals

end Langlands.KazhdanPatterson
