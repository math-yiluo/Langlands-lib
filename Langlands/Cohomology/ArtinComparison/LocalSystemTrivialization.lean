import Langlands.Cohomology.ArtinComparison.ConnectedComplexPoints
import Langlands.Cohomology.ArtinComparison.ConstantEffacement
import Langlands.Cohomology.ArtinComparison.ConstantEffacementDegreeOne
import Langlands.Cohomology.ArtinComparison.SmoothComplexLocallyConnected
import Langlands.Geometry.FormalGroup.DeligneInverseImageCoherence
import Langlands.Topology.FiniteLocallyConstantSheaf

/-! # Étale trivializations of finite locally constant classical sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Cohomology.ArtinComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Given the algebraization of finite covering spaces of the complex points of smooth
affine complex schemes, every finite locally constant classical sheaf of modules on
the complex points of a smooth complex scheme becomes isomorphic to a finite constant
sheaf on the complex points of pointed affine étale refinements. -/
theorem hasAffineEtaleLocalTrivializations_of_isFiniteLocallyConstant
    (hRE : AffineRiemannExistenceStatement) (S : Over (Spec (.of ℂ))) [Smooth S.hom]
    (R : Type) [CommRing R] (G : TopologicalDerivedSections.ModuleSheaf (complexPoints S) R)
    (hG : TopCat.Sheaf.IsFiniteLocallyConstant G) :
    HasAffineEtaleLocalTrivializations S R G := by
  intro x U z
  have : Etale U.hom := U.prop
  let U' : Over (Spec (.of ℂ)) := ((complexEtaleOver S).obj U).left
  have : Smooth U'.hom := inferInstanceAs (Smooth (U.hom ≫ S.hom))
  let y : U.left := z.left (IsLocalRing.closedPoint ℂ)
  have : IsLocallyNoetherian U.left := LocallyOfFiniteType.isLocallyNoetherian U'.hom
  have hdom (u : U.left) : IsDomain (U.left.presheaf.stalk u) :=
    (Langlands.AlgebraicGeometry.smoothNormalDomainStalks (.of ℂ) U'.hom inferInstance u).1
  obtain ⟨O₀, hyO₀, hO₀⟩ :=
    Langlands.AlgebraicGeometry.HenselianBirationalSolution.exists_isIrreducible_open_nhds hdom y
  obtain ⟨O, hOaff, hyO, hOO₀⟩ := exists_isAffineOpen_mem_and_subset hyO₀
  have hOirr : IsIrreducible (O : Set U.left) := ⟨⟨y, hyO⟩, hO₀.2.open_subset O.isOpen hOO₀⟩
  -- the irreducible smooth affine open neighbourhood as a complex scheme
  let Y' : Over (Spec (.of ℂ)) := openOver ℂ U' O
  have : Smooth Y'.hom := inferInstanceAs (Smooth (O.ι ≫ U'.hom))
  have : IsAffine Y'.left := hOaff
  have : IrreducibleSpace Y'.left := Subtype.irreducibleSpace hOirr
  have : ConnectedSpace (complexPoints Y') := connectedSpace_complexPoints_of_smooth Y'
  have : LocallyConnectedSpace (complexPoints Y') :=
    locallyConnectedSpace_complexPoints_of_smooth Y'
  let h : Y' ⟶ S := Over.homMk (O.ι ≫ U.hom) (Category.assoc _ _ _)
  let p : complexPoints Y' ⟶ complexPoints S := (schemePointTopCatFunctor ℂ ℂ).map h
  -- the trivializing finite covering and its algebraization
  obtain ⟨M, hM, E, π, hπ, hπs, hπf, htriv⟩ :=
    TopCat.Sheaf.exists_trivializing_finiteCovering (hG.pullback p)
  obtain ⟨V, hVfin, e, he⟩ := hRE Y' E π hπ hπs hπf
  have : Etale V.hom := V.prop
  have : IsAffine V.left := by
    have : IsAffine ((Functor.fromPUnit Y'.left).obj V.right) := hOaff
    exact isAffine_of_isAffineHom V.hom
  let W : S.left.Etale := MorphismProperty.Over.mk ⊤ (V.hom ≫ O.ι ≫ U.hom) inferInstance
  let g : W ⟶ U := MorphismProperty.Over.homMk (V.hom ≫ O.ι) (Category.assoc _ _ _)
  -- the point of the refinement over the given point
  have hz : z.left ≫ U.hom = x.left := Over.w z
  let ya : RingPoint ℂ U' ℂ := Over.homMk z.left (by
    change z.left ≫ (U.hom ≫ S.hom) = (ringTest ℂ ℂ).hom
    exact (Category.assoc z.left U.hom S.hom).symm.trans
      ((congrArg (fun f => f ≫ S.hom) hz).trans (Over.w x)))
  have hya := (range_subset_open_iff_closedPoint ℂ U' ℂ O ya).mpr hyO
  let yO : RingPoint ℂ Y' ℂ := openPointLift ℂ U' ℂ O ya hya
  have hyO' : yO.left ≫ O.ι = z.left :=
    congrArg (fun t : RingPoint ℂ U' ℂ => t.left) (openPointMap_lift ℂ U' ℂ O ya hya)
  obtain ⟨t, ht⟩ := hπs yO
  let A' := (classicalSiteMap Y').obj V
  let v : RingPoint ℂ ((complexEtaleOver Y').obj V).left ℂ := e.inv t
  have hvl : v.left ≫ V.hom = yO.left := by
    have h1 : (e.inv ≫ e.hom ≫ π) t = π t := by rw [e.inv_hom_id_assoc]
    rw [he] at h1
    exact congrArg (fun t : RingPoint ℂ Y' ℂ => t.left) (h1.trans ht)
  have hw : v.left ≫ (V.hom ≫ O.ι ≫ U.hom) = x.left := by
    rw [reassoc_of% hvl, reassoc_of% hyO', hz]
  let w : (complexEtalePoint S x).fiber.obj W := Over.homMk v.left hw
  have hgw : (complexEtalePoint S x).fiber.map g w = z := by
    apply Over.OverMorphism.ext
    change v.left ≫ (V.hom ≫ O.ι) = z.left
    rw [reassoc_of% hvl, hyO']
  -- the classical restriction is the ordinary pullback along the composite
  let A := (classicalSiteMap S).obj W
  let k : ((complexEtaleOver S).obj W).left ≅ ((complexEtaleOver Y').obj V).left :=
    Over.isoMk (Iso.refl V.left) (by
      change 𝟙 V.left ≫ V.hom ≫ O.ι ≫ U.hom ≫ S.hom = (V.hom ≫ O.ι ≫ U.hom) ≫ S.hom
      simp only [Category.id_comp, Category.assoc])
  let q : A.left ⟶ E := (schemePointTopCatFunctor ℂ ℂ).map k.hom ≫ e.hom
  have hA : A.hom = (q ≫ π) ≫ p := by
    rw [Category.assoc ((schemePointTopCatFunctor ℂ ℂ).map k.hom) e.hom π, he]
    change (schemePointTopCatFunctor ℂ ℂ).map ((complexEtaleOver S).obj W).hom =
      ((schemePointTopCatFunctor ℂ ℂ).map k.hom ≫
        (schemePointTopCatFunctor ℂ ℂ).map ((complexEtaleOver Y').obj V).hom) ≫
        (schemePointTopCatFunctor ℂ ℂ).map h
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
  refine ⟨W, g, w, M, hgw, inferInstanceAs (IsAffine V.left), hM, ⟨?_⟩⟩
  exact (TopCat.LocalHomeomorphOver.restrictionIsoOrdinary A.hom A.prop R).app G ≪≫
    eqToIso (congrArg (fun f => (TopCat.Sheaf.pullback (ModuleCat.{0} R) f).obj G) hA) ≪≫
    ((Langlands.DeligneFormalSpace.inverseImageCompIso R p (q ≫ π)).app G).symm ≪≫
    (htriv A.left q).some

end Langlands.Cohomology.ArtinComparison
