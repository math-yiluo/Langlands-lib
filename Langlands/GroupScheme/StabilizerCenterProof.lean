import Langlands.GroupScheme.StabilizerCenter
import Langlands.GroupScheme.Descent.Reindex

/-! # Factorization and pullback of the centre in stabilizers -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.ActionStabilizer
open Descent

variable {S : Scheme.{u}} {G Z : GroupScheme S} {X T : Over S}
  (b : SchemeAction G X) (z : Z ⟶ G) (hz : IsSchemeTheoreticCenter z)
  (hb : center G ≤ b.kernel)

/-- The centre map lifts the centre inclusion over the acted-on scheme. -/
@[reassoc] theorem centerToStabilizer_comp :
    centerToStabilizer b z hz hb ≫ stabilizerHom b = (GroupScheme.baseChange X.hom).map z :=
  (stabilizerHom_represents b).factorHom_comp _ _

/-- The centre map over any family lifts the centre inclusion over its parameter scheme. -/
@[reassoc] theorem centerToFibre_comp (x : T ⟶ X) :
    centerToFibre b x z hz hb ≫ fibreHom b x.left x.w = (GroupScheme.baseChange T.hom).map z := by
  unfold centerToFibre fibreHom
  rw [Category.assoc, ← Category.assoc ((GroupScheme.baseChange x.left).map _),
    ← Functor.map_comp, centerToStabilizer_comp, pullbackComparison_naturality,
    Iso.inv_hom_id_assoc]

/-- Factoring the inclusion characterizes the centre map over a family. -/
theorem centerToFibre_unique (x : T ⟶ X)
    (f : (GroupScheme.baseChange T.hom).obj Z ⟶
      (GroupScheme.baseChange x.left).obj (stabilizerGroup b)) :
    f ≫ fibreHom b x.left x.w = (GroupScheme.baseChange T.hom).map z ↔
      f = centerToFibre b x z hz hb := by
  refine ⟨fun h => ?_, fun h => h.symm ▸ centerToFibre_comp b z hz hb x⟩
  apply ((stabilizerHom_represents b).baseChange x.left).hom_ext
  apply (cancel_mono (pullbackComparison X.hom x.left T.hom x.w G).hom).mp
  rw [Category.assoc, Category.assoc]
  exact h.trans (centerToFibre_comp b z hz hb x).symm

/-- The comparison for a composite family, with the inner comparison inverted. -/
private theorem map_inv_comp_pullbackComparison {V W Y : Scheme.{u}} (q : Y ⟶ S) (f : V ⟶ Y) (a : W ⟶ V)
    (r : V ⟶ S) (s : W ⟶ S) (hf : f ≫ q = r) (ha : a ≫ r = s) (Z : GroupScheme S) :
    (baseChange a).map (pullbackComparison q f r hf Z).inv ≫
      (pullbackComparison f a (a ≫ f) rfl ((baseChange q).obj Z)).hom =
    (pullbackComparison r a s ha Z).hom ≫
      (pullbackComparison q (a ≫ f) s (by rw [Category.assoc, hf, ha]) Z).inv := by
  subst r
  have hs : (a ≫ f) ≫ q = s := (Category.assoc _ _ _).trans ha
  subst hs
  apply (cancel_mono (pullbackComparison q (a ≫ f) ((a ≫ f) ≫ q) rfl Z).hom).mp
  rw [Category.assoc (obj := GroupScheme W), Category.assoc (obj := GroupScheme W),
    Iso.inv_hom_id, Category.comp_id,
    ← pullbackComparison_assoc, ← Category.assoc, ← Functor.map_comp,
    Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- The centre map commutes with every change of parameter scheme. -/
theorem centerToFibre_naturality (x : T ⟶ X) {U : Over S} (a : U ⟶ T) :
    (GroupScheme.baseChange a.left).map (centerToFibre b x z hz hb) ≫
        (pullbackComparison x.left a.left (a ≫ x).left rfl (stabilizerGroup b)).hom =
      (pullbackComparison T.hom a.left U.hom a.w Z).hom ≫ centerToFibre b (a ≫ x) z hz hb := by
  unfold centerToFibre
  rw [Functor.map_comp, Category.assoc, pullbackComparison_naturality, ← Category.assoc]
  erw [map_inv_comp_pullbackComparison X.hom x.left a.left T.hom U.hom x.w a.w Z, Category.assoc]

/-- The centre factors uniquely through the stabilizers, compatibly with pullback. -/
theorem stabilizerCenter : StabilizerCenterStatement.{u} := by
  intro S G Z X b z hz hb
  exact ⟨centerToStabilizer_comp b z hz hb, fun x =>
    ⟨centerToFibre_unique b z hz hb x, centerToFibre_naturality b z hz hb x⟩⟩

end Langlands.GroupScheme.ActionStabilizer
