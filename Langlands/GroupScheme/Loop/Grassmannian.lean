import Langlands.GroupScheme.Loop.Framed
import Langlands.GroupScheme.TorsorPullbackComparison
import Langlands.GroupScheme.Descent.Reindex

/-! Functoriality of framed disc classes. -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

namespace Langlands.GroupScheme.Loop

section Coherence

open Descent

variable {S T U V : Scheme.{u}}

private def along {a : T ⟶ S} {b : U ⟶ S} {G : GroupScheme S}
    (P : FppfTorsor ((baseChange a).obj G)) (f : U ⟶ T) (w : f ≫ a = b) :=
  (P.pullback f).changeGroup (pullbackComparison a f b w G)

private def chain {H : GroupScheme S} {P Q R : FppfTorsor H}
    (e : P.Hom Q) (d : Q.Hom R) : P.Hom R :=
  (show P ⟶ Q from e) ≫ (show Q ⟶ R from d)

private def reindex {H K : GroupScheme S} (P : FppfTorsor H) {e d : H ≅ K} (h : e = d) :
    (P.changeGroup e).Hom (P.changeGroup d) where
  iso := Iso.refl _
  equivariant := by subst d; simp

private theorem comparison_id (a : T ⟶ S) (G : GroupScheme S) :
    pullbackComparison a (𝟙 T) a (Category.id_comp _) G = baseChangeIdIso ((baseChange a).obj G) := by
  apply Iso.ext
  apply Grp.hom_ext
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · exact (pullbackComparison_hom_fst a (𝟙 T) a (Category.id_comp _) G).trans
      (congrArg (fun z => z ≫ pullback.fst G.X.hom a)
        (baseChangeIdIso_hom_left ((baseChange a).obj G))).symm
  · exact (Over.w _).trans (Over.w _).symm

variable {a : T ⟶ S} {b : U ⟶ S} {c : V ⟶ S} {G : GroupScheme S}
    (P : FppfTorsor ((baseChange a).obj G))

private theorem along_id (f : T ⟶ T) (w : f ≫ a = a) (hf : f = 𝟙 T) :
    ∃ e : (along P f w).Hom P, e.iso.hom.left = pullback.fst P.X.hom f := by
  subst f
  refine ⟨chain (reindex _ (comparison_id a G)) P.pullbackId, ?_⟩
  change 𝟙 _ ≫ P.pullbackId.iso.hom.left = _
  rw [Category.id_comp]
  exact P.pullbackId_hom_left

private theorem comparison_comp (f : U ⟶ T) (g : V ⟶ U) (r : V ⟶ T)
    (wf : f ≫ a = b) (wg : g ≫ b = c) (wr : r ≫ a = c) (h : g ≫ f = r) :
    (baseChange g).mapIso (pullbackComparison a f b wf G) ≪≫ pullbackComparison b g c wg G =
      pullbackComparison f g r h ((baseChange a).obj G) ≪≫ pullbackComparison a r c wr G := by
  subst b
  subst c
  exact Iso.ext (pullbackComparison_assoc a g f r h G)

private theorem along_comp (f : U ⟶ T) (g : V ⟶ U) (r : V ⟶ T)
    (wf : f ≫ a = b) (wg : g ≫ b = c) (wr : r ≫ a = c) (h : g ≫ f = r) :
    ∃ e : (along (along P f wf) g wg).Hom (along P r wr),
      e.iso.hom.left ≫ pullback.fst P.X.hom r =
        pullback.fst (P.pullback f).X.hom g ≫ pullback.fst P.X.hom f := by
  let i := pullbackComparison a f b wf G
  let j := pullbackComparison b g c wg G
  let k := pullbackComparison a r c wr G
  let l := pullbackComparison f g r h ((baseChange a).obj G)
  let Q := (P.pullback f).pullback g
  let t := (P.pullback f).changeGroupPullback i g
  let u := Q.changeGroupTrans ((baseChange g).mapIso i) j
  let v := reindex Q (comparison_comp (G := G) f g r wf wg wr h)
  let z := (Q.changeGroupTrans l k).symm
  let e := (P.pullbackComparison f g r h).changeGroup k
  refine ⟨chain (chain (chain (chain (t.changeGroup j) u) v) z) e, ?_⟩
  change ((((𝟙 _ ≫ 𝟙 _) ≫ 𝟙 _) ≫ 𝟙 _) ≫ (P.pullbackComparison f g r h).iso.hom.left) ≫ _ = _
  simp only [Category.id_comp]
  exact P.pullbackComparison_hom_fst f g r h

end Coherence

variable {k : CommRingCat.{u}} {A B C : CommAlgCat.{u} k}
    {G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}

theorem discSpecMap_id (A : CommAlgCat.{u} k) :
    (discSpecMap (𝟙 A)).left = 𝟙 (discSpec A).left := by
  unfold discSpecMap
  rw [(disc k).map_id, op_id, CategoryTheory.Functor.map_id]
  rfl

theorem puncturedSpecMap_id (A : CommAlgCat.{u} k) :
    (puncturedSpecMap (𝟙 A)).left = 𝟙 (puncturedSpec A).left := by
  unfold puncturedSpecMap
  rw [(punctured k).map_id, op_id, CategoryTheory.Functor.map_id]
  rfl

theorem discSpecMap_comp (f : A ⟶ B) (g : B ⟶ C) :
    (discSpecMap (f ≫ g)).left = (discSpecMap g).left ≫ (discSpecMap f).left := by
  unfold discSpecMap
  rw [(disc k).map_comp, op_comp, Functor.map_comp]
  rfl

theorem puncturedSpecMap_comp (f : A ⟶ B) (g : B ⟶ C) :
    (puncturedSpecMap (f ≫ g)).left = (puncturedSpecMap g).left ≫ (puncturedSpecMap f).left := by
  unfold puncturedSpecMap
  rw [(punctured k).map_comp, op_comp, Functor.map_comp]
  rfl

theorem Framed.map_id_rel (x : Framed G A) : (x.map (𝟙 A)).Rel x := by
  obtain ⟨e, he⟩ := along_id x.P _ (Over.w (discSpecMap (𝟙 A))) (discSpecMap_id A)
  refine ⟨e, ?_⟩
  apply Over.OverMorphism.ext
  refine (congrArg (fun z => (x.map (𝟙 A)).frame.left ≫ z) he).trans ?_
  refine (map_frame_fst (𝟙 A) x).trans ?_
  exact (congrArg (fun z => z ≫ x.frame.left) (puncturedSpecMap_id A)).trans (Category.id_comp _)

theorem Framed.map_comp_rel (x : Framed G A) (f : A ⟶ B) (g : B ⟶ C) :
    ((x.map f).map g).Rel (x.map (f ≫ g)) := by
  obtain ⟨e, he⟩ := along_comp x.P _ _ _ (Over.w (discSpecMap f)) (Over.w (discSpecMap g))
    (Over.w (discSpecMap (f ≫ g))) (discSpecMap_comp f g).symm
  refine ⟨e, ?_⟩
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun z => ((x.map f).map g).frame.left ≫ z) he).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (fun z => z ≫ pullback.fst x.P.X.hom (discSpecMap f).left)
      (map_frame_fst g (x.map f))).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (fun z => (puncturedSpecMap g).left ≫ z) (map_frame_fst f x)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (fun z => z ≫ x.frame.left) (puncturedSpecMap_comp f g).symm).trans
      (map_frame_fst (f ≫ g) x).symm
  · exact (Over.w _).trans (Over.w _).symm

/-- The affine Grassmannian functor of framed fppf torsors on the disc. -/
def grassmannian (G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))) :
    CommAlgCat.{u} k ⥤ Type (u + 1) where
  obj A := Grassmannian G A
  map f := TypeCat.ofHom (mapGrassmannian G f)
  map_id A := by
    ext x
    exact Quotient.inductionOn x (fun y => Quotient.sound (Framed.map_id_rel y))
  map_comp f g := by
    ext x
    exact Quotient.inductionOn x (fun y => Quotient.sound (Framed.map_comp_rel y f g).symm)

end Langlands.GroupScheme.Loop
