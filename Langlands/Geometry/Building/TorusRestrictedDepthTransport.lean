import Langlands.Geometry.Building.RootValueTorusRestriction
import Langlands.Geometry.Building.CrossTorusValuation
import Langlands.Geometry.Building.RootDatumValuationGaloisAction
import Langlands.Geometry.Building.ChevalleyApartmentScaling
import Langlands.GroupScheme.Rational.ParabolicWhiteheadIsomorphism

/-! # Transport of torus-restricted depth subgroups -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.GroupScheme.SU3Root

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Geometry.Building

section Transport

variable {k : Type u} [Field k]
  {S T S' T' : CommGroupScheme (Spec (CommRingCat.of k))}
  {G H : GroupScheme (Spec (CommRingCat.of k))}
  {i : T.toGrp ⟶ G} {j : T'.toGrp ⟶ H}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [Mono i.hom.hom.left] [Mono j.hom.hom.left]
  {φ : RootFunctionFamily T G} {ψ : RootFunctionFamily T' H}

/-- A bijection of upper characters and an isomorphism of rational points
that preserve the root filtrations and restriction multipliers transport
the whole torus-restricted depth subgroup. -/
theorem torusRestrictedRootDepthSubgroup_map
    (hφ : IsRootDatumValuation i φ) (hψ : IsRootDatumValuation j ψ)
    (f : S ⟶ T) (f' : S' ⟶ T') (a : characterLattice S) (a' : characterLattice S')
    (e : characterLattice T ≃ characterLattice T') (p : rationalPoints G ≃* rationalPoints H)
    (hroot : ∀ χ, χ ∈ relativeRoots i ↔ e χ ∈ relativeRoots j)
    (hmul : ∀ (χ : characterLattice T) (m : ℕ), f ≫ χ = m • a ↔ f' ≫ e χ = m • a')
    (hfil : ∀ χ r g, p g ∈ rootFiltration j ψ (e χ) r ↔ g ∈ rootFiltration i φ χ r)
    (r : ℝ) :
    (torusRestrictedRootDepthSubgroup hφ f a r).map p.toMonoidHom =
      torusRestrictedRootDepthSubgroup hψ f' a' r := by
  simp only [torusRestrictedRootDepthSubgroup, Subgroup.map_iSup]
  apply le_antisymm
  · refine iSup_le fun χ => iSup_le fun hχ => iSup_le fun m =>
      iSup_le fun hm => iSup_le fun heq => ?_
    refine le_iSup_of_le (e χ) (le_iSup_of_le ((hroot χ).mp hχ) (le_iSup_of_le m
      (le_iSup_of_le hm (le_iSup_of_le ((hmul χ m).mp heq) ?_))))
    rintro g ⟨z, hz, rfl⟩
    exact (hfil χ (m * r) z).mpr hz
  · refine iSup_le fun χ' => iSup_le fun hχ => iSup_le fun m =>
      iSup_le fun hm => iSup_le fun heq => ?_
    obtain ⟨χ, rfl⟩ := e.surjective χ'
    refine le_iSup_of_le χ (le_iSup_of_le ((hroot χ).mpr hχ) (le_iSup_of_le m
      (le_iSup_of_le hm (le_iSup_of_le ((hmul χ m).mpr heq) ?_))))
    intro g hg
    refine ⟨p.symm g, (hfil χ (m * r) (p.symm g)).mp ?_, p.apply_symm_apply g⟩
    rw [p.apply_symm_apply]
    exact hg

variable [Smooth G.X.hom] [Smooth H.X.hom]

/-- If root membership agrees and depth membership agrees at every level,
then the torus-restricted values at the two points agree. -/
theorem torusRestrictedRootFunctionFamily_eq_of_depths_iff
    (hS : IsSplitTorus S.toGrp) (hT : IsSplitTorus T.toGrp)
    (hE : RelativeRoot.HasOppositeFactorPairs i) (hφ : IsRootDatumValuation i φ)
    (hS' : IsSplitTorus S'.toGrp) (hT' : IsSplitTorus T'.toGrp)
    (hE' : RelativeRoot.HasOppositeFactorPairs j) (hψ : IsRootDatumValuation j ψ)
    (f : S ⟶ T) (f' : S' ⟶ T') (a : characterLattice S) (a' : characterLattice S')
    (g : rationalPoints G) (g' : rationalPoints H)
    (hroot : a ∈ relativeRoots (CommGroupScheme.groupHom f ≫ i) ↔
      a' ∈ relativeRoots (CommGroupScheme.groupHom f' ≫ j))
    (hdepth : ∀ r, g ∈ torusRestrictedRootDepthSubgroup hφ f a r ↔
      g' ∈ torusRestrictedRootDepthSubgroup hψ f' a' r) :
    torusRestrictedRootFunctionFamily hS hT hE hφ f a g =
      torusRestrictedRootFunctionFamily hS' hT' hE' hψ f' a' g' := by
  by_cases ha : a ∈ relativeRoots (CommGroupScheme.groupHom f ≫ i)
  · have ha' := hroot.mp ha
    have hgiff : g ∈ rootGroupPoints (CommGroupScheme.groupHom f ≫ i) a ↔
        g' ∈ rootGroupPoints (CommGroupScheme.groupHom f' ≫ j) a' := by
      rw [mem_rootGroupPoints_iff_exists_torusRestrictedRootDepth hS hT hE hφ f a ha.1,
        mem_rootGroupPoints_iff_exists_torusRestrictedRootDepth hS' hT' hE' hψ f' a' ha'.1]
      exact exists_congr hdepth
    by_cases hg : g ∈ rootGroupPoints (CommGroupScheme.groupHom f ≫ i) a
    · apply WithTop.eq_of_forall_coe_le_iff
      intro r
      rw [le_torusRestrictedRootFunctionFamily_iff hS hT hE hφ f a ha g hg r,
        le_torusRestrictedRootFunctionFamily_iff hS' hT' hE' hψ f' a' ha' g' (hgiff.mp hg) r]
      exact hdepth r
    · rw [torusRestrictedRootFunctionFamily_eq_top_of_not_mem hS hT hE hφ f a g hg,
        torusRestrictedRootFunctionFamily_eq_top_of_not_mem hS' hT' hE' hψ f' a' g'
          (mt hgiff.mpr hg)]
  · rw [torusRestrictedRootFunctionFamily_eq_top_of_not_mem_roots hS hT hE hφ f a ha,
      torusRestrictedRootFunctionFamily_eq_top_of_not_mem_roots hS' hT' hE' hψ f' a'
        (mt hroot.mpr ha)]

end Transport

section Valuation

variable {k : Type u} [Field k]
  {S T T' : CommGroupScheme (Spec (CommRingCat.of k))}
  {G H : GroupScheme (Spec (CommRingCat.of k))}
  {i : T.toGrp ⟶ G} {j : T'.toGrp ⟶ H}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [Mono i.hom.hom.left] [Mono j.hom.hom.left]
  [Smooth G.X.hom] [Smooth H.X.hom]
  {φ ψ : RootFunctionFamily T G}

/-- Torus-restricted values are compatible with simultaneous transport of the
upper torus and the ambient group. -/
theorem torusRestrictedRootFunctionFamily_transport
    (hS : IsSplitTorus S.toGrp) (hT : IsSplitTorus T.toGrp) (hT' : IsSplitTorus T'.toGrp)
    (hE : RelativeRoot.HasOppositeFactorPairs i) (hE' : RelativeRoot.HasOppositeFactorPairs j)
    (hφ : IsRootDatumValuation i φ) (e : T ≅ T') (p : G ≅ H)
    (h : i ≫ p.hom = CommGroupScheme.groupHom e.hom ≫ j)
    (hψ : IsRootDatumValuation j (RootFunctionFamily.transportEquiv e p φ))
    (f : S ⟶ T) (a : characterLattice S) (g : rationalPoints G) :
    torusRestrictedRootFunctionFamily hS hT hE hφ f a g =
      torusRestrictedRootFunctionFamily hS hT' hE' hψ (f ≫ e.hom) a
        (rationalPoints.map p.hom g) := by
  let eG : rationalPoints G ≃* rationalPoints H :=
    { toFun := rationalPoints.map p.hom
      invFun := rationalPoints.map p.inv
      left_inv := fun z => by
        simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
          Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id]
      right_inv := fun z => by
        simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom,
          Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
      map_mul' := (rationalPoints.map p.hom).map_mul }
  have hcomp : (CommGroupScheme.groupHom f ≫ i) ≫ p.hom =
      CommGroupScheme.groupHom (Iso.refl S).hom ≫ (CommGroupScheme.groupHom (f ≫ e.hom) ≫ j) := by
    rw [Category.assoc, h]
    change CommGroupScheme.groupHom f ≫ CommGroupScheme.groupHom e.hom ≫ j =
      𝟙 S.toGrp ≫ (CommGroupScheme.groupHom f ≫ CommGroupScheme.groupHom e.hom) ≫ j
    simp only [Category.id_comp, Category.assoc]
  apply torusRestrictedRootFunctionFamily_eq_of_depths_iff hS hT hE hφ hS hT' hE' hψ
  · have hr := roots_mem_of_transport_iff (Iso.refl S) p hcomp a
    simpa only [relativeRoots_eq_roots, characterLattice.congr_apply, Iso.refl_inv,
      Category.id_comp] using hr.symm
  · intro r
    have hmap := torusRestrictedRootDepthSubgroup_map hφ hψ f (f ≫ e.hom) a a
      (characterLattice.congr e).toEquiv eG
      (fun χ => (roots_mem_of_transport_iff e p h χ).symm)
      (fun χ m => by
        change f ≫ χ = m • a ↔ (f ≫ e.hom) ≫ (characterLattice.congr e) χ = m • a
        rw [characterLattice.congr_apply, Category.assoc, Iso.hom_inv_id_assoc])
      (rootFiltration_transport_iff e p h φ) r
    rw [← hmap]
    exact (Subgroup.mem_map_iff_mem eG.injective).symm

/-- Transport with a specified target family, inclusion, and rational point. -/
theorem torusRestrictedRootFunctionFamily_transport_of_eq
    (hS : IsSplitTorus S.toGrp) (hT : IsSplitTorus T.toGrp) (hT' : IsSplitTorus T'.toGrp)
    (hE : RelativeRoot.HasOppositeFactorPairs i) (hE' : RelativeRoot.HasOppositeFactorPairs j)
    (hφ : IsRootDatumValuation i φ) (e : T ≅ T') (p : G ≅ H)
    (h : i ≫ p.hom = CommGroupScheme.groupHom e.hom ≫ j)
    {ψ' : RootFunctionFamily T' H} (hval : RootFunctionFamily.transportEquiv e p φ = ψ')
    (hψ : IsRootDatumValuation j ψ')
    (f : S ⟶ T) (f' : S ⟶ T') (a : characterLattice S)
    (g : rationalPoints G) (g' : rationalPoints H)
    (hf : f ≫ e.hom = f') (hg : rationalPoints.map p.hom g = g') :
    torusRestrictedRootFunctionFamily hS hT hE hφ f a g =
      torusRestrictedRootFunctionFamily hS hT' hE' hψ f' a g' := by
  subst ψ'
  subst f'
  subst g'
  exact torusRestrictedRootFunctionFamily_transport hS hT hT' hE hE' hφ e p h hψ f a g

/-- Scaling an upper valuation by a positive factor commutes with torus
restriction, including the values at infinity. -/
theorem torusRestrictedRootFunctionFamily_scale
    (hS : IsSplitTorus S.toGrp) (hT : IsSplitTorus T.toGrp)
    (hE : RelativeRoot.HasOppositeFactorPairs i)
    (hφ : IsRootDatumValuation i φ) (hψ : IsRootDatumValuation i ψ)
    {c : ℝ} (hc : 0 < c) (hscale : ∀ a g, ψ a g = scaleTop c (φ a g))
    (f : S ⟶ T) (a : characterLattice S) (g : rationalPoints G) :
    torusRestrictedRootFunctionFamily hS hT hE hψ f a g =
      scaleTop c (torusRestrictedRootFunctionFamily hS hT hE hφ f a g) := by
  let ρ := torusRestrictedRootFunctionFamily hS hT hE hφ f
  let ρ' : RootFunctionFamily S G := ⟨fun χ z => scaleTop c (ρ χ z)⟩
  have heq : ρ' = torusRestrictedRootFunctionFamily hS hT hE hψ f := by
    apply torusRestrictedRootFunctionFamily_unique hS hT hE hψ f
    · intro χ hχ z
      change scaleTop c (ρ χ z) = ⊤
      rw [torusRestrictedRootFunctionFamily_eq_top_of_not_mem_roots hS hT hE hφ f χ hχ z,
        scaleTop_top]
    · intro χ _ z hz
      change scaleTop c (ρ χ z) = ⊤
      rw [torusRestrictedRootFunctionFamily_eq_top_of_not_mem hS hT hE hφ f χ z hz,
        scaleTop_top]
    · intro χ hχ r
      have hr : r = c * (r / c) := by field_simp
      rw [hr, torusRestrictedRootDepthSubgroup_scale hφ hψ hc hscale,
        ← rootFiltration_torusRestrictedRootFunctionFamily hS hT hE hφ f χ hχ]
      ext z
      simp only [mem_rootFiltration]
      apply and_congr_right
      intro _
      change ((c * (r / c) : ℝ) : WithTop ℝ) ≤ scaleTop c (ρ χ z) ↔
        ((r / c : ℝ) : WithTop ℝ) ≤ ρ χ z
      rw [← scaleTop_coe, (scaleTop_strictMono hc).le_iff_le]
  exact congrArg (fun σ : RootFunctionFamily S G => σ a g) heq.symm

end Valuation

end Langlands.Geometry.Building
