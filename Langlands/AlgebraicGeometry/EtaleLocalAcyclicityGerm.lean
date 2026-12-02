import WeilConjectures.AlgebraicGeometry.Local.LocalAcyclicityAbelianSheaf
import WeilConjectures.AlgebraicGeometry.PointedEtaleSectionCone.PointedEtaleSectionConeStalkIso
import WeilConjectures.AlgebraicGeometry.Strict.Henselization.StrictHenselizationClosedLift
import WeilConjectures.AlgebraicGeometry.StrictHenselizationLocalStructure
import WeilConjectures.AlgebraicGeometry.StrictHenselizationPointEvaluationProperties
import WeilConjectures.AlgebraicGeometry.StrictlyHenselianSectionsStalk

/-! # The strict-local germ in the local acyclicity map -/

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Etale

set_option backward.isDefEq.respectTransparency false in
private theorem isIso_strictLocalRestriction
    {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (s : Spec (.of Ω) ⟶ S)
    (G : Sheaf S.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    IsIso (Classical.choose ((strictLocalSectionCone s).existsUnique_restriction G)) := by
  obtain ⟨hl, hs⟩ := strictHenselizationLocalStructure s
  let := hl
  let : Algebra (S.residueField (s (IsLocalRing.closedPoint Ω))) Ω :=
    (Scheme.descResidueField (Scheme.stalkClosedPointTo s)).hom.toAlgebra
  let ψ := Scheme.strictHenselizationPointEvaluationToSep s rfl
  have : IsLocalHom ψ := IsLocalHom.of_surjective ψ
    (Scheme.strictHenselizationPointEvaluationToSep_surjective s rfl)
  let ι := (IntermediateField.val
    (separableClosure (S.residueField (s (IsLocalRing.closedPoint Ω))) Ω)).toRingHom
  have : IsLocalHom ι := inferInstance
  have : IsLocalHom (Scheme.smallStrictHenselizationColimitIso s).hom.hom :=
    isLocalHom_of_isIso _
  have : IsLocalHom (Scheme.strictHenselizationRingPointEvaluation s) := by
    change IsLocalHom ((ι.comp ψ).comp (Scheme.smallStrictHenselizationColimitIso s).hom.hom)
    infer_instance
  let y := Spec.map (CommRingCat.ofHom (Scheme.strictHenselizationRingPointEvaluation s))
  have hy : y default = IsLocalRing.closedPoint (Scheme.strictHenselizationRing s) := by
    rw [Subsingleton.elim (default : Spec (.of Ω)) (IsLocalRing.closedPoint Ω)]
    exact IsLocalRing.comap_closedPoint (Scheme.strictHenselizationRingPointEvaluation s)
  refine (strictLocalSectionCone s).isIso_restriction y
    (Scheme.strictHenselizationClosedLift_over s) ?_ G
    ((Scheme.strictlyHenselianSections_geometricStalk_isIso hs y hy).1 _) _
    ((strictLocalSectionCone s).existsUnique_restriction G).choose_spec.1
  intro i
  let n := (equivSmallModel.{u} (Scheme.strictHenselizationNeighbourhoods s)).inverse.obj i
  change y ≫ (strictLocalNeighbourhoodSection s i).left ≫
    pullback.fst ((Scheme.AffineEtale.Spec S).obj n.1).hom
      (Scheme.strictHenselizationStructuralMap s) = n.2.left
  dsimp only [n]
  simp only [strictLocalNeighbourhoodSection,
    MorphismProperty.Over.homMk, Over.homMk, CostructuredArrow.homMk]
  erw [pullback.lift_fst]
  simpa only [Scheme.isoSpec_Spec_inv, Category.assoc] using!
    Scheme.strictHenselizationRingPointEvaluation_pointed s i

/-- In degree zero, the local acyclicity map is invertible exactly when pullback
of global sections from the strict localization to the variety of vanishing
cycles is invertible. -/
theorem isIso_localAcyclicityAlpha_iff_isIso_globalSectionsUpperStarMap
    {X S : Scheme.{u}} (f : X ⟶ S) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ X) {Ω' : Type u} [Field Ω'] [IsAlgClosed Ω']
    (t : Spec (.of Ω') ⟶ Scheme.strictHenselizationScheme (x ≫ f))
    (G : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    IsIso (localAcyclicityAlpha f x t G) ↔
      IsIso (globalSectionsUpperStarMap AddCommGrpCat.{u + 1}
        (pullback.fst (localAcyclicityStrictMap f x) t)
        ((upperStar AddCommGrpCat.{u + 1} (Scheme.strictHenselizationStructuralMap x)).obj G)) := by
  let p := pullback.fst (localAcyclicityStrictMap f x) t
  let a := Scheme.strictHenselizationStructuralMap x
  let r := Classical.choose ((strictLocalSectionCone x).existsUnique_restriction G)
  let m := globalSectionsUpperStarMap AddCommGrpCat.{u + 1} p ((upperStar AddCommGrpCat.{u + 1} a).obj G)
  let e := (Sheaf.Γ (localAcyclicityFiber f x t).smallEtaleTopology AddCommGrpCat.{u + 1}).mapIso
    ((upperStarComp AddCommGrpCat.{u + 1} p a).app G).symm
  have : IsIso r := isIso_strictLocalRestriction x G
  change IsIso (r ≫ m ≫ e.hom) ↔ IsIso m
  exact (isIso_comp_left_iff r (m ≫ e.hom)).trans
    (@isIso_comp_right_iff _ _ _ _ _ m e.hom e.isIso_hom)

end AlgebraicGeometry.Etale
