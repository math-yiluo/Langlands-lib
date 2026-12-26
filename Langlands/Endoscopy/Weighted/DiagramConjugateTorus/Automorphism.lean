import Langlands.Endoscopy.Weighted.DiagramConjugateTorus.Descent
import Langlands.GroupScheme.Rational.MinimalPseudoParabolicRangeReduction
import Langlands.GroupScheme.SubgroupFunctor.FpqcDescent
import Langlands.GroupScheme.Rational.SplitRankTransport

/-! # Automorphisms preserving the conjugate torus

If an automorphism `θ` of `G` preserves a closed subgroup `t : T → G` and fixes the
conjugator `g`, then it preserves every closed subgroup `s : S → G` whose base change is
the conjugate of that of `t` by `g⁻¹` (`exists_aut_restrict`). -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.DiagramConjugateTorus

open GroupScheme LocalGalois.Separable GaloisPointComparison

set_option backward.isDefEq.respectTransparency false

universe u

section Automorphism

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

/-- An automorphism `θ` of `G` that fixes the conjugator `g` and preserves `T` (restricting to
`α`) preserves the conjugate torus `S`. -/
theorem exists_aut_restrict {G : GroupScheme (Spec (CommRingCat.of F))}
    {S T : CommGroupScheme (Spec (CommRingCat.of F))} (s : S.toGrp ⟶ G) (t : T.toGrp ⟶ G)
    (hs : IsClosedSubgroup s) (g : G.affinePoints (CommAlgCat.of F K))
    (c : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj S ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T)
    (hc : GeometricLie.ConjugatesTori K s t g c)
    (θ : Aut G) (α : Aut T.toGrp) (hθα : t ≫ θ.asIso.hom = α.asIso.hom ≫ t)
    (hθg : G.affinePointsTarget θ.asIso.hom (CommAlgCat.of F K) g = g) :
    ∃ β : Aut S.toGrp, s ≫ θ.asIso.hom = β.asIso.hom ≫ s := by
  let B := GroupScheme.baseChange (algebraBaseMap F K)
  let x : rationalPoints (B.obj G) := (baseChangeCoeffEquiv F K G).symm g
  have hxg : x = GeometricLie.sectionOver K g := coeffEquiv_symm_eq_sectionOver G g
  -- `θ` fixes the conjugator over `K`.
  have hxθ : rationalPoints.map (B.map θ.asIso.hom) x = x := by
    apply (baseChangeCoeffEquiv F K G).injective
    rw [baseChangeCoeffEquiv_map, MulEquiv.apply_symm_apply, hθg]
  have hxθ' : x⁻¹ ≫ (B.map θ.asIso.hom).hom.hom = x⁻¹ := by
    change rationalPoints.map (B.map θ.asIso.hom) x⁻¹ = x⁻¹
    rw [map_inv, hxθ]
  let c' : B.obj S.toGrp ≅ B.obj T.toGrp :=
    { hom := CommGroupScheme.groupHom c.hom
      inv := CommGroupScheme.groupHom c.inv
      hom_inv_id := congrArg Additive.toMul c.hom_inv_id
      inv_hom_id := congrArg Additive.toMul c.inv_hom_id }
  have hs' : B.map s = c'.hom ≫ B.map t ≫ ((B.obj G).innerIso x⁻¹).hom := by
    have hc' : c'.hom ≫ B.map t = B.map s ≫ ((B.obj G).innerIso x).hom := by
      rw [hxg]
      exact hc
    rw [innerIso_inv_hom, ← Category.assoc, hc', Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have key : B.map (s ≫ θ.asIso.hom) =
      (c'.hom ≫ B.map α.asIso.hom ≫ c'.inv) ≫ B.map s := by
    rw [Functor.map_comp, hs', Category.assoc, Category.assoc, innerIso_hom_comp, hxθ',
      ← Functor.map_comp_assoc, hθα, Functor.map_comp, Category.assoc, Category.assoc,
      Category.assoc, Iso.inv_hom_id_assoc]
  let eS : B.obj S.toGrp ≅ B.obj S.toGrp := c' ≪≫ B.mapIso α.asIso ≪≫ c'.symm
  have hrangeK : SubgroupFunctor.range (B.map (s ≫ θ.asIso.hom)) =
      SubgroupFunctor.range (B.map s) := by
    rw [key]
    exact SubgroupFunctor.range_iso_comp eS (B.map s)
  obtain ⟨hsurj, hflat, hqc⟩ := fieldExtension_fpqc F K
  have hsθ : IsClosedSubgroup (s ≫ θ.asIso.hom) := IsClosedSubgroup.comp_iso hs θ.asIso
  have : IsClosedImmersion s.hom.hom.left := hs
  have : IsClosedImmersion (s ≫ θ.asIso.hom).hom.hom.left := hsθ
  have : Mono s.hom.hom := Over.mono_of_mono_left _
  have : Mono (s ≫ θ.asIso.hom).hom.hom := Over.mono_of_mono_left _
  have hrange : SubgroupFunctor.range (s ≫ θ.asIso.hom) = SubgroupFunctor.range s := by
    refine SubgroupFunctor.range_eq_of_baseChange_eq (algebraBaseMap F K) _ _ ?_
    rw [← SubgroupFunctor.range_baseChangeHom, ← SubgroupFunctor.range_baseChangeHom]
    exact hrangeK
  refine ⟨Aut.of (hsθ.sourceIsoOfRangeEq hs hrange), ?_⟩
  exact (IsClosedSubgroup.sourceIsoOfRangeEq_hom_comp hsθ hs hrange).symm

end Automorphism

end Langlands.Endoscopy.Weighted.DiagramConjugateTorus
