import Langlands.Cohomology.ArtinComparison.InverseImage
import Mathlib.Algebra.Category.ModuleCat.AB
import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Sites.Point.Skyscraper
import Mathlib.Topology.Sheaves.Points

/-! # Exactness of classical inverse image -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def pointOver {T : TopCat} (x : T) : Over T :=
  Over.mk (TopCat.ofHom (X := TopCat.of PUnit) ⟨fun _ => x, continuous_const⟩)

private abbrev localFiber {T : TopCat} (x : T) : T.LocalHomeomorphOver ⥤ Type :=
  MorphismProperty.Over.forget TopCat.isLocalHomeomorph ⊤ T ⋙
    coyoneda.obj (op (pointOver x))

private instance {T : TopCat} (x : T) : IsCofiltered (localFiber x).Elements :=
  Functor.isCofiltered_elements _

private abbrev atPoint {T : TopCat} {x : T} {U : T.LocalHomeomorphOver}
    (z : (localFiber x).obj U) : U.left :=
  z.left PUnit.unit

private theorem atPoint_hom {T : TopCat} {x : T} {U : T.LocalHomeomorphOver}
    (z : (localFiber x).obj U) : U.hom (atPoint z) = x :=
  ConcreteCategory.congr_hom (Over.w z) PUnit.unit

private def localFiberMk {T : TopCat} {x : T} {U : T.LocalHomeomorphOver}
    (y : U.left) (hy : U.hom y = x) : (localFiber x).obj U :=
  Over.homMk (TopCat.ofHom ⟨fun _ => y, continuous_const⟩) (by ext; exact hy)

private theorem atPoint_injective {T : TopCat} {x : T} {U : T.LocalHomeomorphOver} :
    Function.Injective (atPoint (x := x) (U := U)) := by
  intro y z h
  apply Over.OverMorphism.ext
  ext ⟨⟩
  exact h

private def localPoint {T : TopCat} (x : T) :
    (TopCat.LocalHomeomorphOver.topology T).Point where
  fiber := localFiber x
  initiallySmall := by
    let F := Functor.Elements.precomp (TopCat.LocalHomeomorphOver.opensInclusion T) (localFiber x)
    refine initiallySmall_of_essentiallySmall_weakly_initial_objectProperty F.essImage ?_
    intro p
    let y := atPoint p.2
    have hcov := Functor.IsCoverDense.is_cover
      (G := TopCat.LocalHomeomorphOver.opensInclusion T)
      (K := TopCat.LocalHomeomorphOver.topology T) p.1
    obtain ⟨V, f, ⟨B, i, j, hj, rfl⟩, v, hv⟩ :=
      TopCat.LocalHomeomorphOver.mem_topology_iff.mp hcov y
    let b : B := i.left v
    have hy : j.left b = y := hv
    have hb : (b : T) = x := by
      have h := ConcreteCategory.congr_hom (MorphismProperty.Over.w j) b
      exact h.symm.trans ((congrArg (fun z => p.1.hom z) hy).trans (atPoint_hom p.2))
    let q := ((TopCat.LocalHomeomorphOver.opensInclusion T) ⋙ localFiber x).elementsMk B
      (localFiberMk b hb)
    exact ⟨F.obj q, ⟨q, ⟨Iso.refl _⟩⟩, ⟨⟨j, atPoint_injective hy⟩⟩⟩
  jointly_surjective {U} S hS z := by
    obtain ⟨V, f, hf, v, hv⟩ := TopCat.LocalHomeomorphOver.mem_topology_iff.mp hS (atPoint z)
    have h := ConcreteCategory.congr_hom (MorphismProperty.Over.w f) v
    refine ⟨V, f, hf, localFiberMk v (h.symm.trans ?_), atPoint_injective hv⟩
    exact (congrArg (fun y => U.hom y) hv).trans (atPoint_hom z)

private def opensFiberIso {T : TopCat} (x : T) :
    (Opens.pointGrothendieckTopology x).fiber ≅
      TopCat.LocalHomeomorphOver.opensInclusion T ⋙ (localPoint x).fiber :=
  NatIso.ofComponents (fun U => Equiv.toIso
    { toFun := fun h => localFiberMk ⟨x, h.down.down⟩ rfl
      invFun := fun z => ⟨⟨atPoint_hom z ▸ (atPoint z).2⟩⟩
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun z => atPoint_injective (Subtype.ext (by
        change x = (show U from atPoint z).val
        exact (atPoint_hom z).symm)) })
    (by
      intro U V f
      ext h
      exact atPoint_injective (Subtype.ext rfl))

section Restriction

variable {C D : Type*} [Category* C] [Category* D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  (F : C ⥤ D) [F.IsContinuous J K] (A : Type*) [Category* A] [HasProducts.{0} A]
  (p : J.Point.{0}) (q : K.Point.{0}) (e : p.fiber ≅ F ⋙ q.fiber)

private def skyscraperRestrictionIso :
    q.skyscraperSheafFunctor ⋙ F.sheafPushforwardContinuous A J K ≅
      p.skyscraperSheafFunctor := by
  let e' : q.skyscraperPresheafFunctor (A := A) ⋙
      (Functor.whiskeringLeft Cᵒᵖ Dᵒᵖ A).obj F.op ≅ p.skyscraperPresheafFunctor :=
    Functor.flipping.functor.mapIso
      (Functor.isoWhiskerRight (NatIso.op e) (piConst.flip : (Type)ᵒᵖ ⥤ A ⥤ A))
  refine NatIso.ofComponents
    (fun M => (fullyFaithfulSheafToPresheaf J A).preimageIso (e'.app M)) ?_
  intro M N f
  apply (sheafToPresheaf J A).map_injective
  exact e'.hom.naturality f

end Restriction

variable (X : Over (Spec (.of ℂ))) [LocallyOfFiniteType X.hom] (R : Type) [CommRing R]

/-- The point of the small étale site associated to a complex point. -/
def complexEtalePoint (x : complexPoints X) : X.left.smallEtaleTopology.Point :=
  Scheme.pointSmallEtale (show Spec (.of ℂ) ⟶ X.left from x.left)

private def geometricFiberIso (x : complexPoints X) :
    (complexEtalePoint X x).fiber ≅ classicalSiteMap X ⋙ (localPoint x).fiber :=
  NatIso.ofComponents (fun U => Equiv.toIso
    { toFun := fun z =>
        let y : Langlands.AlgebraicGeometry.PointTopology.RingPoint ℂ
            ((complexEtaleOver X).obj U).left ℂ :=
          Over.homMk z.left (by
            change z.left ≫ (U.hom ≫ X.hom) =
              (Langlands.AlgebraicGeometry.PointTopology.ringTest ℂ ℂ).hom
            have hz : z.left ≫ U.hom = x.left := Over.w z
            exact (Category.assoc z.left U.hom X.hom).symm.trans
              ((congrArg (fun f => f ≫ X.hom) hz).trans (Over.w x)))
        localFiberMk y (by
          apply Langlands.AlgebraicGeometry.PointTopology.RingPoint.ext
          exact Over.w z)
      invFun := fun z =>
        Over.homMk (atPoint z).left (congrArg (fun (t : complexPoints X) => t.left) (atPoint_hom z))
      left_inv := fun z => Over.OverMorphism.ext rfl
      right_inv := fun z => atPoint_injective (by
        apply Langlands.AlgebraicGeometry.PointTopology.RingPoint.ext
        rfl) })
    (by
      intro U V f
      ext z
      apply atPoint_injective
      apply Langlands.AlgebraicGeometry.PointTopology.RingPoint.ext
      rfl)

private def classicalSkyscraperIso (x : complexPoints X) :
    (Opens.pointGrothendieckTopology x).skyscraperSheafFunctor ⋙ directImage X R ≅
      (complexEtalePoint X x).skyscraperSheafFunctor := by
  let E := TopCat.LocalHomeomorphOver.opensSheafEquiv (complexPoints X) (ModuleCat.{0} R)
  let H := (classicalSiteMap X).sheafPushforwardContinuous (ModuleCat.{0} R)
    X.left.smallEtaleTopology (TopCat.LocalHomeomorphOver.topology (complexPoints X))
  let q := localPoint x
  let e := skyscraperRestrictionIso (TopCat.LocalHomeomorphOver.opensInclusion (complexPoints X))
    (ModuleCat.{0} R) (Opens.pointGrothendieckTopology x) q (opensFiberIso x)
  change _ ⋙ (E.functor ⋙ H) ≅ _
  change q.skyscraperSheafFunctor ⋙ E.inverse ≅ _ at e
  exact (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerRight e.symm E.functor ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ E.counitIso ≪≫
      Functor.rightUnitor _) H ≪≫
    skyscraperRestrictionIso (classicalSiteMap X) (ModuleCat.{0} R)
      (complexEtalePoint X x) q (geometricFiberIso X x)

/-- The stalk of the classical inverse image is the stalk at the same complex geometric point. -/
def inverseImageStalkIso (x : complexPoints X) :
    inverseImage X R ⋙ (Opens.pointGrothendieckTopology x).sheafFiber (A := ModuleCat.{0} R) ≅
      (complexEtalePoint X x).sheafFiber :=
  Adjunction.leftAdjointUniq
    (Adjunction.ofNatIsoRight
      ((adjunction X R).comp (Opens.pointGrothendieckTopology x).skyscraperSheafAdjunction)
      (classicalSkyscraperIso X R x))
    (complexEtalePoint X x).skyscraperSheafAdjunction

/-- Finite limits for the classical inverse image are detected on ordinary stalks. -/
instance inverseImage_preservesFiniteLimits : PreservesFiniteLimits (inverseImage X R) := by
  refine preservesFiniteLimits_of_preservesFiniteLimitsOfSize.{0} (inverseImage X R) ?_
  intro I _ _
  constructor
  intro D
  constructor
  intro c hc
  have hP := (Opens.isConservativeFamilyOfPoints_pointsGrothendieckTopology
    (complexPoints X)).jointlyReflectIsomorphisms (ModuleCat.{0} R)
  refine ⟨hP.jointlyReflectsLimit ?_⟩
  intro i
  apply Nonempty.some
  obtain ⟨_, ⟨x⟩⟩ := i
  let L := (Opens.pointGrothendieckTopology x).sheafFiber (A := ModuleCat.{0} R)
  have : PreservesLimit D (inverseImage X R ⋙ L) :=
    preservesLimit_of_natIso D (inverseImageStalkIso X R x).symm
  exact ⟨isLimitOfPreserves (inverseImage X R ⋙ L) hc⟩

/-- Classical direct image carries injective module sheaves to injective module sheaves. -/
instance directImage_preservesInjectiveObjects :
    (directImage X R).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms (adjunction X R)

end Langlands.Cohomology.ArtinComparison
