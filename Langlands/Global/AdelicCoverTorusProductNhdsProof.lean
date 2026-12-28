import Langlands.Global.AdelicCoverTorusProductNhdsStatement
import Langlands.Global.AdelicSpreadAffineTopologyProof
import Langlands.Global.AdelicSpreadExistenceProof
import Langlands.Global.AdelicSpreadSmoothOpenProof
import Langlands.GroupScheme.AffinePointRingPointComparison
import Langlands.GroupScheme.SimplyConnected.DerivedCoverTorusProductSmoothProof
import Langlands.GroupScheme.Torus.RelativeFieldComparison
import Langlands.GroupScheme.Torus.RelativeGeometry

/-! # Neighborhoods from the derived cover and a maximal torus -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField IsDedekindDomain
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj Topology

namespace Langlands.GroupScheme

/-- The geometric fibers of a surjective product map are connected when the
scheme-theoretic intersection is geometrically connected. -/
theorem geometricallyConnected_subgroupProductMap {S : Scheme.{u}}
    {V C U : GroupScheme S} [IsSeparated C.X.hom] (j : V ⟶ U) (c : C ⟶ U)
    (hc : IsClosedSubgroup c) (hE : GeometricallyConnected (subgroupIntersection j c).X.hom)
    (hsurj : Surjective (subgroupProductMap j c).left) :
    GeometricallyConnected (subgroupProductMap j c).left := by
  let q := (SubgroupProductOrbit.action j c).orbitMap 1
  let e := RelativeRoot.ProductGeometry.secondFactorInversionIso V C
  have he : e.hom ≫ q = subgroupProductMap j c :=
    RelativeRoot.ProductGeometry.secondFactorInversionIso_hom_comp_orbitMap j c
  have hq : Surjective q.left := by
    have hcomp : Surjective (e.hom.left ≫ q.left) := by
      rw [← Over.comp_left, he]
      exact hsurj
    exact Surjective.of_comp e.hom.left q.left
  let i := SubgroupProductOrbit.intersectionDiagonal j c
  have hi : IsClosedSubgroup i := SubgroupProductOrbit.closed_intersectionDiagonal j c hc
  have : Mono i.hom.hom.left := hi.mono
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  have hpb := (QuotientCell.multiplication_isPullback i (𝟙 (V ⊗ C).X) q
    (SubgroupProductOrbit.orbit_fibers j c)).map (Over.forget S)
  change IsPullback (QuotientCell.multiplication i (𝟙 (V ⊗ C).X)).left
    (fst (V ⊗ C).X (subgroupIntersection j c).X).left q.left ((𝟙 _) ≫ q).left at hpb
  simp only [Category.id_comp] at hpb
  have hp : GeometricallyConnected (fst (V ⊗ C).X (subgroupIntersection j c).X).left := by
    change GeometricallyConnected (pullback.fst (V ⊗ C).X.hom (subgroupIntersection j c).X.hom)
    infer_instance
  have : MorphismProperty.DescendsAlong
      (@GeometricallyConnected : MorphismProperty Scheme.{u}) @Surjective :=
    GeometricallyConnected.descendsAlong_surjective
  have hconn : GeometricallyConnected q.left := MorphismProperty.of_isPullback_of_descendsAlong
    (P := @GeometricallyConnected) (Q := @Surjective) hpb.flip hq hp
  have : IsIso e.hom.left := (Over.forget _).map_isIso e.hom
  rw [← he, Over.comp_left]
  exact (MorphismProperty.cancel_left_of_respectsIso @GeometricallyConnected e.hom.left _).mpr hconn

end Langlands.GroupScheme

namespace Langlands.Global

open GroupScheme

/-- Openness for scheme maps of affine finite type group schemes, with no
compatibility with the group laws required. -/
theorem isOpenMap_adelic_postcomp {F : Type u} [Field F] [NumberField F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom]
    (f : G.X ⟶ H.X) [Smooth f.left] [Surjective f.left] [GeometricallyConnected f.left] :
    IsOpenMap (fun x : AdelicGroupPoints F G => (x ≫ f : AdelicGroupPoints F H)) := by
  obtain ⟨S, X, hX, hXc, ⟨e⟩⟩ := numberFieldSpreadExistence F ∅ G.X
  obtain ⟨T, Y, hY, hYc, ⟨e'⟩⟩ := numberFieldSpreadExistence F ∅ H.X
  have hopen := adelicSpreadSmoothOpen.2 F S.val T.val X Y G.X H.X e e' f
  rw [numberFieldSpreadAffineTopology F S.val X G.X e,
    numberFieldSpreadAffineTopology F T.val Y H.X e'] at hopen
  let A := CommAlgCat.of F (AdeleRing (𝓞 F) F)
  let eG := G.affinePointsRingPointHomeomorph A
  let eH := H.affinePointsRingPointHomeomorph A
  have he : (fun x => eH.symm (eG x ≫ f)) =
      (fun x : AdelicGroupPoints F G => (x ≫ f : AdelicGroupPoints F H)) := by
    funext x
    apply eH.injective
    exact (eH.apply_symm_apply (eG x ≫ f)).trans
      (G.affinePointsRingPointHomeomorph_postcomp A f x).symm
  rw [← he]
  exact eH.symm.isOpenMap.comp (hopen.comp eG.isOpenMap)

/-- The product of the simply connected derived cover and a maximal torus
contains a neighborhood of the identity on adelic points. -/
theorem adelicCoverTorusProductNhds : AdelicCoverTorusProductNhdsStatement.{u} := by
  intro F _ _ G D C T d π t hc ht
  have hG := hc.isConnectedReductive
  have hC := hc.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : IsClosedImmersion t.hom.hom.left := ht.2.1
  have hT : IsAffineHom T.toGrp.X.hom := by
    rw [← t.hom.hom.w]
    infer_instance
  let B := C ⊗ T.toGrp
  have : IsAffineHom C.X.hom := hC.isAffineHom
  have : IsAffineHom B.X.hom :=
    prop_tensor_hom (@IsAffineHom) C.X T.toGrp.X hC.isAffineHom hT
  have : Smooth B.X.hom := prop_tensor_hom (@Smooth) C.X T.toGrp.X hC.smooth ht.1.smooth
  have : IsAffine B.X.left := isAffine_of_isAffineHom B.X.hom
  let f : B.X ⟶ G.X := subgroupProductMap (π ≫ d) t
  have : Smooth f.left := derivedCoverTorusProductSmooth F G D C T d π t hc ht
  have hs : Surjective f.left := surjective_subgroupProductMap_of_surjective_first π d t
    hc.isSimplyConnectedCover.isCentralIsogeny.surjective
    (derivedMaximalTorusProductSurjectivity F G D T d t hG hc.isDerivedSubgroup ht)
  have hE := derivedCoverMaximalTorusPreimage F G D C T d π t hc ht
  have : GeometricallyConnected f.left := geometricallyConnected_subgroupProductMap
    (π ≫ d) t ht.2.1 hE.isRelativeTorus.geometricallyConnected hs
  have hop := isOpenMap_adelic_postcomp (G := B) (H := G) f
  have h1 : (1 : AdelicGroupPoints F G) ∈
      (fun x : AdelicGroupPoints F B => x ≫ f) '' Set.univ := by
    refine ⟨1, Set.mem_univ _, ?_⟩
    change (1 : AdelicGroupPoints F B) ≫ subgroupProductMap (π ≫ d) t = 1
    rw [subgroupProductMap, MonObj.comp_mul, MonObj.one_comp, MonObj.one_comp, one_mul]
  apply Filter.mem_of_superset ((hop _ isOpen_univ).mem_nhds h1)
  rintro _ ⟨x, _, rfl⟩
  refine ⟨x ≫ fst C.X T.toGrp.X, x ≫ snd C.X T.toGrp.X, ?_⟩
  change ((x ≫ fst C.X T.toGrp.X) ≫ (π ≫ d).hom.hom) *
    ((x ≫ snd C.X T.toGrp.X) ≫ t.hom.hom) = x ≫ f
  simp only [f, subgroupProductMap, MonObj.comp_mul, Category.assoc]

end Langlands.Global
