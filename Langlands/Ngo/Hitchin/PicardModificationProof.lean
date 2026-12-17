import Langlands.Ngo.Hitchin.PicardModification
import Langlands.Ngo.Hitchin.PicardFamilyComponentsProof
import Langlands.GroupScheme.TorsorModificationProof
import Langlands.AlgebraicGeometry.EtaleFamilyComponentsProof

/-! # Interpolation of geometric classes by modified torsors -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.AlgebraicGeometry.EtaleFamilyComponents

universe u

namespace Langlands.GroupScheme.FppfTorsor

/-- Transport the overlap equation along an isomorphism of structure groups. -/
theorem IsModification.changeGroup {S : Scheme.{u}} {G H : GroupScheme S} {U D K : Over S}
    {i : K ⟶ U} {j : K ⟶ D} {g : K ⟶ G.X} {P : FppfTorsor G}
    (h : IsModification i j g P) (e : G ≅ H) :
    IsModification i j (g ≫ e.hom.hom.hom) (P.changeGroup e) := by
  obtain ⟨s, t, ht⟩ := h
  refine ⟨s, t, ?_⟩
  have he : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 G.X :=
    ((Grp.forget (Over S)).mapIso e).hom_inv_id
  rw [P.changeGroup_smul, Category.assoc, he, Category.comp_id]
  exact ht

end Langlands.GroupScheme.FppfTorsor

namespace Langlands.Ngo.Hitchin

set_option maxHeartbeats 800000

variable {B : Scheme.{u}} (X : Over B) {A : Over B} {C : Over X.left}
  (J : CommGroupScheme C.left) (a : Parameter X C A)

/-- The projections from the test curves commute with a change of test. -/
theorem testCurveMap_natural {T V : Over A.left} (f : V ⟶ T) :
    (parameterTests X a).map f ≫ testCurveMap X a T = testCurveMap X a V := by
  apply Over.OverMorphism.ext
  change ((Over.pullback X.hom).map ((Over.map A.hom).map f)).left ≫
    ((Over.pullback X.hom).map (testProjection A T)).left =
    ((Over.pullback X.hom).map (testProjection A V)).left
  rw [← Over.comp_left, ← Functor.map_comp, testProjection_natural]

/-- The same two frames give a modification after restriction to any test. -/
theorem isTestModification_reindex {D : ModificationSquare (family X A).left}
    {g : D.K ⟶ (centralizer X J a).X} {P : Picard X J a}
    (hP : FppfTorsor.IsModification D.i D.j g P) (T : Over A.left) :
    IsTestModification X J a D g T ((FppfTorsor.reindex J.toGrp (testCurveMap X a T)).obj P) :=
  (hP.pullback (testCurveMap X a T).left).changeGroup
    (FppfTorsor.groupComparison J.toGrp (testCurveMap X a T))

variable [Smooth J.X.hom] (h : GeometricCentralizersAffine X J a)
  {M : Type u} [AddCommGroup M] {q : GeometricComponentMaps (geometricPicardGroup X J a h) M}
  {D : ModificationSquare (family X A).left} {g : M → (D.K ⟶ (centralizer X J a).X)}

/-- The restriction of a global modification has the prescribed component
at every geometric lift to the test. -/
theorem picardValues_modification (hg : GivesGeometricClasses X J a h q D g)
    {m : M} {P : Picard X J a} (hP : FppfTorsor.IsModification D.i D.j (g m) P)
    (U : A.left.Etale) :
    picardValues X J a h U
      ((FppfTorsor.reindex J.toGrp (testCurveMap X a ((Scheme.Etale.forget A.left).obj U))).obj P)
        = label q U m := by
  funext p t
  let T := (Scheme.Etale.forget A.left).obj U
  let f : Over.mk p.s ⟶ T := t
  let e := (FppfTorsor.reindexComp J.toGrp ((parameterTests X a).map f)
    (testCurveMap X a T)).app P
  have he := picardClass_iso (testCurve X A (Over.mk p.s))
    (testCentralizer X J a (Over.mk p.s)) e
  refine he.trans ?_
  rw [testCurveMap_natural]
  exact hg m p _ (isTestModification_reindex X J a hP (Over.mk p.s))

/-- Gluing one torsor on the entire curve family suffices for all étale tests. -/
theorem exists_picard_modification (H : GroupScheme (family X A).left) [IsAffineHom H.X.hom]
    (ι : (centralizer X J a).toGrp ⟶ H) [IsOpenImmersion ι.hom.hom.left]
    (hg : GivesGeometricClasses X J a h q D g) (m : M) :
    ∃ P : Picard X J a, FppfTorsor.IsModification D.i D.j (g m) P ∧
      ∀ U : A.left.Etale, picardValues X J a h U
        ((FppfTorsor.reindex J.toGrp (testCurveMap X a ((Scheme.Etale.forget A.left).obj U))).obj P)
          = label q U m := by
  have := centralizer_smooth X J a
  obtain ⟨P, hP⟩ := (FppfTorsor.torsorModificationStatement _ _ H ι D.U D.D D.K
    D.i D.j D.overlap D.excision (g m)).1
  exact ⟨P, hP, picardValues_modification X J a h hg hP⟩

/-- Modified torsors realize the prescribed labels and give the quotient description
of Picard component families under the rigidification hypotheses. -/
theorem picardModification : PicardModificationStatement.{u} := by
  intro B X A C J _ a h H _ ι _ M _ q D g hg
  have realize := exists_picard_modification X J a h H ι hg
  refine ⟨realize, ?_⟩
  intro x _ E N hN hq
  obtain ⟨hs, ho⟩ := picardFamilyComponents B X A C J a h x E
  refine Langlands.AlgebraicGeometry.etaleFamilyComponents A.left _ _ hs ho M q N hN hq ?_
  intro U m
  obtain ⟨P, _, hP⟩ := realize m
  intro p t
  refine ⟨U, 𝟙 U, t, by simp, ?_⟩
  exact ⟨_, hP U⟩

end Langlands.Ngo.Hitchin
