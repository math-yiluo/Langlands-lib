import Langlands.AlgebraicGeometry.PointedStrictHenselization
import WeilConjectures.AlgebraicGeometry.Local.LocalAcyclicityAbelianSheaf
import WeilConjectures.AlgebraicGeometry.PointedEtaleSectionCone.PointedEtaleSectionConeStalkIso
import WeilConjectures.AlgebraicGeometry.StrictHenselizationRingResidue
import WeilConjectures.AlgebraicGeometry.StrictlyHenselianSectionsStalk

/-! # The strict-local sections test for étale local acyclicity -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

open Etale Scheme

/-- The canonical restriction from the geometric stalk to sections on the strict
henselization is the inverse of the strict-local germ isomorphism. -/
theorem isIso_strictLocalRestriction {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ X) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    IsIso (Classical.choose ((strictLocalSectionCone x).existsUnique_restriction F)) := by
  classical
  let r := Classical.choose ((strictLocalSectionCone x).existsUnique_restriction F)
  have hr := (Classical.choose_spec ((strictLocalSectionCone x).existsUnique_restriction F)).1
  let : Algebra (X.residueField (x (IsLocalRing.closedPoint Ω))) Ω :=
    (descResidueField (stalkClosedPointTo x)).hom.toAlgebra
  obtain ⟨hlocal, hstrict, _, _, σ, ⟨hpoint, hbase⟩, _⟩ :=
    strictHenselizationRingResidue x rfl
  let := hlocal
  let k := ((IntermediateField.val
    (separableClosure (X.residueField (x (IsLocalRing.closedPoint Ω))) Ω)).toRingHom.comp
      σ.toRingHom).comp (IsLocalRing.residue (strictHenselizationRing x))
  let y := Spec.map (CommRingCat.ofHom k)
  have hy : y default = IsLocalRing.closedPoint (strictHenselizationRing x) := by
    rw [Subsingleton.elim (default : Spec (.of Ω)) (IsLocalRing.closedPoint Ω)]
    change PrimeSpectrum.comap k (IsLocalRing.closedPoint Ω) = _
    unfold k
    rw [PrimeSpectrum.comap_comp]
    exact IsLocalRing.PrimeSpectrum.comap_residue _ _
  refine (strictLocalSectionCone x).isIso_restriction y hbase ?_ F
    ((strictlyHenselianSections_geometricStalk_isIso hstrict y hy).1 _) r hr
  intro i
  let n := (equivSmallModel.{u} (strictHenselizationNeighbourhoods x)).inverse.obj i
  change y ≫ (strictLocalNeighbourhoodSection x i).left ≫
    pullback.fst ((AffineEtale.Spec X).obj n.1).hom (strictHenselizationStructuralMap x) = n.2.left
  dsimp only [n]
  simp only [strictLocalNeighbourhoodSection,
    MorphismProperty.Over.homMk, Over.homMk, CostructuredArrow.homMk]
  erw [pullback.lift_fst]
  simpa only [isoSpec_Spec_inv, Category.assoc] using! hpoint i

private theorem localAcyclicityTest_iff {X S : Scheme.{u}} (f : X ⟶ S)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ X)
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) {K : Type u} [Field K] [IsAlgClosed K]
    (t : Spec (.of K) ⟶ strictHenselizationScheme (x ≫ f)) :
    let r := pullback.fst (localAcyclicityStrictMap f x) t
    let a := strictHenselizationStructuralMap x
    let G := (upperStar AddCommGrpCat.{u + 1} a).obj F
    IsIso (localAcyclicityAlpha f x t F) ∧
      (∀ q : ℕ, 0 < q → IsZero
        ((cohomology AddCommGrpCat.{u + 1} (localAcyclicityFiber f x t) (q : ℤ)).obj
          ((DerivedCategory.singleFunctor _ 0).obj ((upperStar AddCommGrpCat.{u + 1} (r ≫ a)).obj F)))) ↔
    IsIso (globalSectionsUpperStarMap AddCommGrpCat.{u + 1} r G) ∧
      (∀ q : ℕ, 0 < q → IsZero
        ((cohomology AddCommGrpCat.{u + 1} (localAcyclicityFiber f x t) (q : ℤ)).obj
          ((DerivedCategory.singleFunctor _ 0).obj ((upperStar AddCommGrpCat.{u + 1} r).obj G)))) := by
  intro r a G
  let e := (upperStarComp AddCommGrpCat.{u + 1} r a).app F
  refine and_congr ?_ ?_
  · have := isIso_strictLocalRestriction x F
    change IsIso (Classical.choose ((strictLocalSectionCone x).existsUnique_restriction F) ≫
      globalSectionsUpperStarMap AddCommGrpCat.{u + 1} r G ≫ (Sheaf.Γ _ AddCommGrpCat.{u + 1}).map e.inv) ↔ _
    exact (isIso_comp_left_iff _ _).trans (isIso_comp_right_iff _ _)
  · refine forall_congr' fun q => imp_congr_right fun _ => ?_
    let eq := ((DerivedCategory.singleFunctor _ 0) ⋙ cohomology AddCommGrpCat.{u + 1}
      (localAcyclicityFiber f x t) (q : ℤ)).mapIso e
    exact ⟨fun h => h.of_iso eq.symm, fun h => h.of_iso eq⟩

/-- Local acyclicity can be tested using iterated inverse images and pullback of
sections from the strict henselization, with the image geometric point specified. -/
theorem isLocallyAcyclicAtRelative_iff_strictLocalSections {X S : Scheme.{u}} (f : X ⟶ S)
    {Ω : Type u} [Field Ω] [IsAlgClosed Ω] {x : Spec (.of Ω) ⟶ X}
    {s : Spec (.of Ω) ⟶ S} (h : x ≫ f = s)
    (b : strictHenselizationScheme x ⟶ strictHenselizationScheme s)
    (hb : b = strictHenselizationMapOfCompEq f h) (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}) :
    IsLocallyAcyclicAtRelative f x F ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (t : Spec (.of K) ⟶ strictHenselizationScheme s),
        let r := pullback.fst b t
        let G := (upperStar AddCommGrpCat.{u + 1} (strictHenselizationStructuralMap x)).obj F
        IsIso (globalSectionsUpperStarMap AddCommGrpCat.{u + 1} r G) ∧
          ∀ q : ℕ, 0 < q → IsZero ((cohomology AddCommGrpCat.{u + 1} (pullback b t) (q : ℤ)).obj
            ((DerivedCategory.singleFunctor _ 0).obj ((upperStar AddCommGrpCat.{u + 1} r).obj G))) := by
  subst b
  subst s
  exact ⟨fun H K _ _ t => (localAcyclicityTest_iff f x F t).1 (H K t),
    fun H K _ _ t => (localAcyclicityTest_iff f x F t).2 (H K t)⟩

end Langlands.AlgebraicGeometry
