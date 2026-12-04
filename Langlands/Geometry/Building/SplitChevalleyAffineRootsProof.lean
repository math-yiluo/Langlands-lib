import Langlands.Geometry.Building.SplitChevalleyAffineRootsStatement
import Langlands.GroupScheme.Reductive.PinnedRigidityReduction

/-! # Affine-root levels of the split Chevalley point -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence
open Langlands.GroupScheme.SplitExistence.ChevalleyData

namespace Langlands.Geometry.Building

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The ordinary affine-root criterion becomes the attained field-value criterion
at the pinned split origin. Value zero in every root direction gives specialness. -/
theorem splitChevalleyAffineRoots : SplitChevalleyAffineRootsStatement.{u} := by
  intro k _ G _ p C M ω order horder hvalues
  let : IsClosedImmersion p.inclusion.hom.hom.left := p.isMaximalTorus.2.1
  let : Mono p.inclusion.hom.hom.left := inferInstance
  let D := p.chevalleyApartment M ω order horder hvalues
  let o := p.chevalleyApartmentOrigin M ω order horder hvalues
  change (∀ ψ : D.Apartment →ᵃ[ℝ] ℝ, ψ ∈ D.affineRoots ↔
    ∃ a : relativeRoots p.inclusion, ψ.linear = rootForm p.inclusion a ∧
      ∃ x : k, x ≠ 0 ∧ ω x = (ψ o : WithTop ℝ)) ∧ AffineRootSystem.IsSpecialPoint D.affineRoots o
  have hindex (a : relativeRoots p.inclusion) : ∃ t : p.rootIndex, p.rootDatum.root t = a.val := by
    change a.val ∈ Set.range p.rootDatum.root
    rw [p.isRootDatum.2.1]
    exact a.property
  have hlevels (ψ : D.Apartment →ᵃ[ℝ] ℝ) : ψ ∈ D.affineRoots ↔
      ∃ a : relativeRoots p.inclusion, ψ.linear = rootForm p.inclusion a ∧
        ∃ x : k, x ≠ 0 ∧ ω x = (ψ o : WithTop ℝ) := by
    constructor
    · intro hψ
      obtain ⟨a, hlin, g, -, hg⟩ := D.exists_rootDepthBoundary_of_affineRoot hψ
      obtain ⟨t, ht⟩ := hindex a
      have hgmem : g ∈ rootGroupPoints p.inclusion (p.rootDatum.root t) := ht ▸ (hg o).1.1.1
      obtain ⟨z, hz⟩ := (p.chevalleyRootCoordEquiv M t).surjective ⟨g, hgmem⟩
      have hgz : (p.chevalleyRootCoordEquiv M t (Multiplicative.ofAdd z.toAdd) : rationalPoints G) = g :=
        congrArg Subtype.val hz
      have hω : ω z.toAdd = (ψ o : WithTop ℝ) := by
        rw [← p.chevalleyApartmentOrigin_value M ω order horder hvalues t z.toAdd, hgz, ht]
        exact (hg o).2
      refine ⟨a, hlin, z.toAdd, ?_, hω⟩
      intro hz0
      rw [hz0, AddValuation.map_zero] at hω
      exact WithTop.top_ne_coe hω
    · rintro ⟨a, hlin, x, -, hx⟩
      obtain ⟨t, ht⟩ := hindex a
      let g := p.chevalleyRootCoordEquiv M t (Multiplicative.ofAdd x)
      have hval : o.val a g = (ψ o : WithTop ℝ) := by
        rw [← ht]
        exact (p.chevalleyApartmentOrigin_value M ω order horder hvalues t x).trans hx
      have hmem_g : (g : rationalPoints G) ∈ rootGroupPoints p.inclusion a := ht ▸ g.property
      have hnomem : 2 • a.val ∉ relativeRoots p.inclusion := by
        rw [← ht]
        exact p.hasNoHigherRoots t 2 le_rfl
      refine ⟨a, hlin, fun hsub => ?_⟩
      have hmem : (g : rationalPoints G) ∈ D.affineRootGroup a ψ :=
        (D.mem_affineRootGroup_iff hlin o).mpr ⟨hmem_g, hval.ge⟩
      obtain ⟨q, hq, d, hd, hqd⟩ := hsub hmem
      have hd' : d = 1 := by
        change d ∈ doubleRootGroupPoints p.inclusion a at hd
        simpa only [doubleRootGroupPoints, ite_eq_right hnomem, Subgroup.mem_bot] using hd
      change q * d = (g : rationalPoints G) at hqd
      rw [hd', mul_one] at hqd
      rw [hqd] at hq
      have hgt := ((D.mem_affineRootGroupPlus_iff hlin o).mp hq).2
      rw [hval] at hgt
      exact (lt_irrefl _ hgt)
  refine ⟨hlevels, ?_⟩
  refine (AffineRootSystem.isSpecialPoint_iff_ker (fun ψ hψ => ?_) o).mpr ?_
  · obtain ⟨a, hlin, -⟩ := hψ
    rw [hlin]
    exact Langlands.BruhatTits.SpecialCompact.rootForm_ne_zero_of_split p.isSplitTorus p.inclusion a
  · intro ψ hψ
    obtain ⟨a, hlin, -⟩ := hψ
    let ψ₀ := D.affineFunctional a o 0
    have hzero : ψ₀ o = 0 := by
      rw [KPApartmentData.affineFunctional_apply, vsub_self, map_zero, zero_add]
    have hlin₀ : ψ₀.linear = rootForm p.inclusion a := rfl
    refine ⟨ψ₀, ⟨(hlevels ψ₀).mpr ⟨a, hlin₀, 1, one_ne_zero, ?_⟩, hzero⟩, ?_⟩
    · rw [AddValuation.map_one, hzero, WithTop.coe_zero]
    · rw [hlin, hlin₀]

end Langlands.Geometry.Building
