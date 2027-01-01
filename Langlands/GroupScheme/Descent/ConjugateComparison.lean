import Langlands.GroupScheme.Descent.Data

/-! # Conjugating comparisons between groups over different bases -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.GroupScheme.Descent

variable {B C S : Scheme.{u}} {b : S ⟶ B} {c : S ⟶ C}
  (a : S ⟶ S) (hb : a ≫ b = b) (hc : a ≫ c = c)
  {H H' : GroupScheme B} {G G' : GroupScheme C}

/-- Pull a comparison back along an endomorphism over both bases,
using the canonical identifications on each side. -/
def conjugateComparison (e : (baseChange b).obj H ≅ (baseChange c).obj G) :
    (baseChange b).obj H ≅ (baseChange c).obj G :=
  (pullbackComparison b a b hb H).symm ≪≫ (baseChange a).mapIso e ≪≫
    pullbackComparison c a c hc G

theorem conjugateComparison_square (i : H' ⟶ H) (j : G' ⟶ G)
    (e : (baseChange b).obj H ≅ (baseChange c).obj G)
    (t : (baseChange b).obj H' ≅ (baseChange c).obj G')
    (h : (baseChange b).map i ≫ e.hom = t.hom ≫ (baseChange c).map j) :
    (baseChange b).map i ≫ (conjugateComparison a hb hc e).hom =
      (conjugateComparison a hb hc t).hom ≫ (baseChange c).map j := by
  apply (cancel_epi (pullbackComparison b a b hb H').hom).mp
  simp only [conjugateComparison, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Category.assoc, Iso.hom_inv_id_assoc]
  rw [← pullbackComparison_naturality_assoc, Iso.hom_inv_id_assoc,
    ← Functor.map_comp_assoc, h, Functor.map_comp, Category.assoc,
    pullbackComparison_naturality]

private theorem comparison_point {X Y : Over S} (d : Y.left ⟶ X.left)
    (hd : d ≫ X.hom = Y.hom ≫ a)
    (x : X ⟶ ((baseChange b).obj H).X) (y : Y ⟶ ((baseChange b).obj H).X)
    (h : y.left ≫ pullback.fst H.X.hom b = d ≫ x.left ≫ pullback.fst H.X.hom b) :
    y.left ≫ (pullbackComparison b a b hb H).inv.hom.hom.left ≫
      pullback.fst ((baseChange b).obj H).X.hom a = d ≫ x.left := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pullbackComparison_inv_fst, h]
  · change (_ ≫ _ ≫ _) ≫ ((baseChange b).obj H).X.hom =
      (d ≫ x.left) ≫ ((baseChange b).obj H).X.hom
    rw [Category.assoc, Category.assoc, Category.assoc, pullback.condition, Over.w, hd]
    change y.left ≫ (pullbackComparison b a b hb H).inv.hom.hom.left ≫
      ((baseChange a).obj ((baseChange b).obj H)).X.hom ≫ a = _
    rw [Over.w_assoc, Over.w_assoc]

/-- Precomposition on test schemes commutes with conjugating a comparison
when the points are read in the two original groups. -/
theorem conjugateComparison_point (e : (baseChange b).obj H ≅ (baseChange c).obj G)
    {X Y : Over S} (d : Y.left ⟶ X.left) (hd : d ≫ X.hom = Y.hom ≫ a)
    (x : X ⟶ ((baseChange b).obj H).X) (y : Y ⟶ ((baseChange b).obj H).X)
    (h : y.left ≫ pullback.fst H.X.hom b = d ≫ x.left ≫ pullback.fst H.X.hom b) :
    y.left ≫ (conjugateComparison a hb hc e).hom.hom.hom.left ≫ pullback.fst G.X.hom c =
      d ≫ x.left ≫ e.hom.hom.hom.left ≫ pullback.fst G.X.hom c := by
  have hm : ((baseChange a).map e.hom).hom.hom.left ≫
      pullback.fst ((baseChange c).obj G).X.hom a =
      pullback.fst ((baseChange b).obj H).X.hom a ≫ e.hom.hom.hom.left :=
    pullback.lift_fst _ _ _
  simp only [conjugateComparison, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Grp.comp_hom_hom, Over.comp_left, Category.assoc, pullbackComparison_hom_fst]
  rw [← Category.assoc _ (pullback.fst _ a), hm]
  simp only [Category.assoc]
  rw [← Category.assoc _ (pullback.fst _ a), ← Category.assoc,
    comparison_point a hb d hd x y h, Category.assoc]

section Tower

variable {T : Scheme.{u}} (f : T ⟶ B) (g : S ⟶ T) (hfg : a ≫ g ≫ f = g ≫ f)

/-- A comparison whose source is formed by two successive base changes
can be conjugated whenever the composite base map is fixed. -/
def conjugateTowerComparison
    (e : (baseChange g).obj ((baseChange f).obj H) ≅ (baseChange c).obj G) :
    (baseChange g).obj ((baseChange f).obj H) ≅ (baseChange c).obj G :=
  let r := pullbackComparison f g (g ≫ f) rfl H
  r ≪≫ conjugateComparison a hfg hc (r.symm ≪≫ e)

theorem conjugateTowerComparison_square (i : H' ⟶ H) (j : G' ⟶ G)
    (e : (baseChange g).obj ((baseChange f).obj H) ≅ (baseChange c).obj G)
    (t : (baseChange g).obj ((baseChange f).obj H') ≅ (baseChange c).obj G')
    (h : (baseChange g).map ((baseChange f).map i) ≫ e.hom = t.hom ≫ (baseChange c).map j) :
    (baseChange g).map ((baseChange f).map i) ≫
        (conjugateTowerComparison a hc f g hfg e).hom =
      (conjugateTowerComparison a hc f g hfg t).hom ≫ (baseChange c).map j := by
  simp only [conjugateTowerComparison, Iso.trans_hom, Category.assoc,
    pullbackComparison_naturality_assoc]
  congr 1
  apply conjugateComparison_square
  apply (cancel_epi (pullbackComparison f g (g ≫ f) rfl H').hom).mp
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← pullbackComparison_naturality_assoc, Iso.hom_inv_id_assoc, h]

theorem conjugateTowerComparison_point
    (e : (baseChange g).obj ((baseChange f).obj H) ≅ (baseChange c).obj G)
    {X Y : Over S} (d : Y.left ⟶ X.left) (hd : d ≫ X.hom = Y.hom ≫ a)
    (x : X ⟶ ((baseChange g).obj ((baseChange f).obj H)).X)
    (y : Y ⟶ ((baseChange g).obj ((baseChange f).obj H)).X)
    (h : y.left ≫ pullback.fst ((baseChange f).obj H).X.hom g ≫ pullback.fst H.X.hom f =
      d ≫ x.left ≫ pullback.fst ((baseChange f).obj H).X.hom g ≫ pullback.fst H.X.hom f) :
    y.left ≫ (conjugateTowerComparison a hc f g hfg e).hom.hom.hom.left ≫
      pullback.fst G.X.hom c =
      d ≫ x.left ≫ e.hom.hom.hom.left ≫ pullback.fst G.X.hom c := by
  let r := pullbackComparison f g (g ≫ f) rfl H
  have h' := conjugateComparison_point a hfg hc (r.symm ≪≫ e) d hd
    (x ≫ r.hom.hom.hom) (y ≫ r.hom.hom.hom)
    (by simpa only [r, Over.comp_left, Category.assoc, pullbackComparison_hom_fst] using h)
  have hr : r.hom.hom.hom.left ≫ r.inv.hom.hom.left = 𝟙 _ :=
    congrArg (fun z => z.hom.hom.left) r.hom_inv_id
  simp only [Iso.trans_hom, Iso.symm_hom, Grp.comp_hom_hom, Over.comp_left, Category.assoc] at h'
  rw [← Category.assoc r.hom.hom.hom.left r.inv.hom.hom.left, hr, Category.id_comp] at h'
  simpa only [conjugateTowerComparison, r, Iso.trans_hom, Grp.comp_hom_hom,
    Over.comp_left, Category.assoc] using h'

end Tower
end Langlands.GroupScheme.Descent
