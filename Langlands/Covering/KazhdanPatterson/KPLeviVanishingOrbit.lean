import Langlands.Covering.KazhdanPatterson.KPLeviCuspidalGradeComparison
import Langlands.Covering.KazhdanPatterson.KPLeviVanishingGeometry

/-!
# Covered intersections for an arbitrary orbit of standard parabolics

For a minimal representative `w` of `W_J \ W_K / W_I` with lift `a ∈ M̃_K`, write
`I_w = vanishingRoots I J w` and `J_w = conjugateRoots I_w w`. Inside the covered Levi `M̃_K`
this file identifies the target parabolic intersection `M̃_J ∩ a P̃_I a⁻¹` with the standard
parabolic of `M̃_J` with roots `J_w`, sends its Levi `M̃_{J_w}` onto `M̃_{I_w}` by inverse
conjugation, and shows that the Levi components of `P̃_I ∩ a⁻¹ Ũ_J a` lie in the radical
`Ũ_{I_w} ∩ M̃_I` of the standard parabolic of `M̃_I` with roots `I_w`.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear Aubert.General
open NormalizedTwoCocycle.Extension (projection projection_surjective)

attribute [local instance] trivialCoefficientAction

universe u

section Cover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

local notation "Ṁ" I:max => kpStandardLevi σ I
local notation "P̃" I:max => kpStandardParabolic σ I
local notation "Ũ" I:max => kpStandardUnipotent σ D hn I

variable {I J K : Finset (Fin (r - 1))}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The lifted permutation conjugates `M̃_{I_w}` onto the standard Levi with roots `J_w`. -/
theorem kpLeviRepresentative_vanishingConjugation (w : KPLeviMinimalReps I J K)
    (x : σ.Extension) :
    x ∈ Ṁ (conjugateRoots (vanishingRoots I J w.val) w.val) ↔
      (kpPermutationLift σ w.val)⁻¹ * x * kpPermutationLift σ w.val ∈
        Ṁ (vanishingRoots I J w.val) := by
  simpa only [mem_kpStandardLevi, map_mul, map_inv, projection_kpPermutationLift] using
    mem_conjugateRoots_levi_iff (isMinimalRepresentative_vanishingRoots w.2.1)
      blocksInto_vanishingRoots (projection σ x)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- `M̃_{I_w} = M̃_I ∩ a⁻¹ M̃_J a` for a lift `a` of `w`. -/
theorem kpLeviRepresentative_vanishingLevi_iff (w : KPLeviMinimalReps I J K)
    (x : σ.Extension) :
    x ∈ Ṁ (vanishingRoots I J w.val) ↔
      x ∈ Ṁ I ∧ kpPermutationLift σ w.val * x * (kpPermutationLift σ w.val)⁻¹ ∈ Ṁ J := by
  simpa only [mem_kpStandardLevi, map_mul, map_inv, projection_kpPermutationLift] using
    mem_vanishingRoots_levi_iff w.2.1 (projection σ x)

local notation "A" => (kpStandardLevi σ K)
local notation "M" => (Subgroup.subgroupOf (Ṁ I) A)
local notation "L" => (Subgroup.subgroupOf (Ṁ J) A)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The orbit's parabolic intersection inside the target Levi is the standard parabolic with
roots `J_w`. -/
theorem kpLeviRepresentative_vanishingParabolic_iff (w : KPLeviMinimalReps I J K) (l : L) :
    l ∈ ((P̃ (conjugateRoots (vanishingRoots I J w.val) w.val)).subgroupOf (Ṁ J)).comap
        (subgroupOfToAmbient (Ṁ J) A) ↔
      (kpLeviRepresentative σ I J K w)⁻¹ * l.val * kpLeviRepresentative σ I J K w ∈
        (P̃ I).subgroupOf A := by
  change projection σ l.val.val ∈
      (kpRootShape r (conjugateRoots (vanishingRoots I J w.val) w.val)).parabolic F ↔
    projection σ ((kpPermutationLift σ w.val)⁻¹ * l.val.val * kpPermutationLift σ w.val) ∈
      (kpRootShape r I).parabolic F
  simp only [map_mul, map_inv, projection_kpPermutationLift]
  exact (conj_mem_parabolic_iff_of_levi_vanishingRoots w.2.1 l.2).symm

/-- The radical `Ũ_{I_w} ∩ M̃_I` of the standard parabolic of `M̃_I` with roots `I_w` is
conjugated by the lift into the target radical. -/
theorem kpLeviRepresentative_conj_vanishingRadical (w : KPLeviMinimalReps I J K) (x : M)
    (hx : x ∈ ((Ũ (vanishingRoots I J w.val)).subgroupOf A).subgroupOf M) :
    kpLeviRepresentative σ I J K w * (x : A) * (kpLeviRepresentative σ I J K w)⁻¹ ∈
      (Ũ J).subgroupOf A :=
  kpLeviRepresentative_conj_vanishingRoots σ D hn w x hx x.2

/-- The Levi component of an element of `P̃_I ∩ a⁻¹ Ũ_J a` lies in the radical
`Ũ_{I_w} ∩ M̃_I`. -/
theorem kpLeviRepresentative_vanishing_projection_mem (hIK : I ⊆ K)
    (w : KPLeviMinimalReps I J K) (p : (P̃ I).subgroupOf A)
    (hp : kpLeviRepresentative σ I J K w * (p : A) * (kpLeviRepresentative σ I J K w)⁻¹ ∈
      (Ũ J).subgroupOf A) :
    (kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK).projection p ∈
      ((Ũ (vanishingRoots I J w.val)).subgroupOf A).subgroupOf M := by
  let d := kpStandard_isSemidirectDecomposition_of_subset σ D hn hIK
  let g := kpPermutationLift σ w.val
  let x : σ.Extension := g * p.val.val * g⁻¹
  have hx : x ∈ Ũ J := hp
  have hpx : p.val.val = g⁻¹ * x * g⁻¹⁻¹ := by
    simp only [x, inv_inv, mul_assoc, inv_mul_cancel, mul_one, inv_mul_cancel_left]
  have hpI : projection σ p.val.val ∈ (kpRootShape r I).parabolic F := p.2
  have hpw : p.val.val ∈ Ũ (vanishingRoots I J w.val) := by
    rw [hpx]
    apply conj_mem_kpStandardUnipotent σ hn D hx
    have hxu := projection_mem_kpUnipotent σ D hn hx
    have hconj : projection σ g⁻¹ * projection σ x * (projection σ g⁻¹)⁻¹ =
        (permutation r F w.val)⁻¹ * projection σ x * permutation r F w.val := by
      simp only [g, map_inv, inv_inv, projection_kpPermutationLift]
    rw [hconj]
    apply conj_mem_vanishingRoots_unipotent_of_unipotent w.2.1 hxu
    have hpx' : projection σ p.val.val =
        (permutation r F w.val)⁻¹ * projection σ x * permutation r F w.val := by
      rw [hpx]
      simp only [g, map_mul, map_inv, inv_inv, projection_kpPermutationLift]
    rw [← hpx']
    exact hpI
  have hu : ((d.projection p).val⁻¹ * p.val : A) ∈ (Ũ I).subgroupOf A :=
    d.projection_inv_mul_mem p
  have hu' : ((d.projection p).val.val)⁻¹ * p.val.val ∈ Ũ (vanishingRoots I J w.val) :=
    kpStandardUnipotent_anti σ D hn vanishingRoots_subset hu
  change ((d.projection p).val.val) ∈ Ũ (vanishingRoots I J w.val)
  have he : (d.projection p).val.val = p.val.val * ((d.projection p).val.val⁻¹ * p.val.val)⁻¹ := by
    group
  rw [he]
  exact mul_mem hpw (inv_mem hu')

/-- The radical of the orbit's target parabolic, with roots `J_w`, conjugates into the
inducing radical. -/
theorem kpLeviRepresentative_conj_conjugateVanishingRoots (w : KPLeviMinimalReps I J K) (x : L)
    (hx : x.val.val ∈ Ũ (conjugateRoots (vanishingRoots I J w.val) w.val)) :
    (kpLeviRepresentative σ I J K w)⁻¹ * x.val * kpLeviRepresentative σ I J K w ∈
      (Ũ I).subgroupOf A := by
  change (kpPermutationLift σ w.val)⁻¹ * x.val.val * kpPermutationLift σ w.val ∈ Ũ I
  suffices h : (kpPermutationLift σ w.val)⁻¹ * x.val.val * (kpPermutationLift σ w.val)⁻¹⁻¹ ∈
      Ũ I by
    simpa only [inv_inv] using h
  apply conj_mem_kpStandardUnipotent σ hn D hx
  simp only [map_inv, inv_inv, projection_kpPermutationLift]
  exact conj_mem_unipotent_of_conjugateRoots_vanishingRoots w.2.1
    (projection_mem_kpUnipotent σ D hn hx) x.2

end Cover

end Langlands.KazhdanPatterson
