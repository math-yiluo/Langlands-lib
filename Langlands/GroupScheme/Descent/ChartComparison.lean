import Langlands.GroupScheme.Descent.CoproductTestDatum
import Langlands.GroupScheme.Descent.SolutionRefinement

/-! # Comparing a descended group scheme on the original covering charts -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.GroupScheme.Descent

variable {B U V W T : Scheme.{u}} {p : U ⟶ B} {G : GroupScheme B} {H : GroupScheme U}

/-- Restrict a descent comparison to a chart and use its chosen chart isomorphism. -/
def descendedChartIso {i : V ⟶ U} {f : V ⟶ B} (hf : i ≫ p = f)
    (E : (baseChange p).obj G ≅ H) {X : GroupScheme V} (x : (baseChange i).obj H ≅ X) :
    (baseChange f).obj G ≅ X :=
  chartPullbackIso hf E ≪≫ x

private theorem map_descendedChartIso {i : V ⟶ U} {f : V ⟶ B} (hf : i ≫ p = f)
    (E : (baseChange p).obj G ≅ H) {X : GroupScheme V} (x : (baseChange i).obj H ≅ X)
    (a : T ⟶ V) (ha : (a ≫ i) ≫ p = a ≫ f) :
    (baseChange a).mapIso (descendedChartIso hf E x) =
      (squareComparison p (a ≫ i) f a ha G).symm ≪≫
        (baseChange (a ≫ i)).mapIso E ≪≫ chartPullbackIso rfl x := by
  let c := pullbackComparison f a (a ≫ f) rfl G
  let q := chartPullbackIso (rfl : a ≫ i = a ≫ i) x
  have h := chartPullbackIso_restrict a hf rfl rfl ha E
  have he := congrArg (fun e => c.hom ≫ e.hom ≫ q.hom) h
  apply Iso.ext
  simpa only [descendedChartIso, Functor.mapIso_hom, Functor.map_comp, squareComparison,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, Category.assoc,
    Iso.hom_inv_id_assoc, c, q, chartPullbackIso] using he

private theorem compare_canonical {i : V ⟶ U} {j : W ⟶ U} (f : V ⟶ B) (g : W ⟶ B)
    (a : T ⟶ V) (b : T ⟶ W) (h : a ≫ f = b ≫ g)
    (ha : (a ≫ i) ≫ p = a ≫ f) (hb : (b ≫ j) ≫ p = b ≫ g)
    (h₀ : (a ≫ i) ≫ p = (b ≫ j) ≫ p) :
    (squareComparison p (a ≫ i) f a ha G).symm ≪≫
        (canonicalDatum p G).transition (a ≫ i) (b ≫ j) h₀ =
      squareComparison f a g b h G ≪≫ (squareComparison p (b ≫ j) g b hb G).symm := by
  apply Iso.ext
  apply hom_ext_pullback_tower p (b ≫ j) G
  simp only [Iso.trans_hom, Iso.symm_hom, Grp.comp_hom_hom, Over.comp_left, Category.assoc,
    canonicalDatum_transition_fst, squareComparison, Iso.trans_inv, Iso.symm_inv,
    pullbackComparison_inv_fst, pullbackComparison_hom_fst]

/-- With a compatible global solution, the original chart transitions intertwine
the chart comparisons and the canonical commuting-square comparison. -/
theorem descendedChartIso_overlap {D : Datum p H} (E : (baseChange p).obj G ≅ H)
    (hE : Compatible (canonicalDatum p G) D E.hom)
    {i : V ⟶ U} {j : W ⟶ U} {f : V ⟶ B} {g : W ⟶ B} (hf : i ≫ p = f) (hg : j ≫ p = g)
    {X : GroupScheme V} {Y : GroupScheme W}
    (x : (baseChange i).obj H ≅ X) (y : (baseChange j).obj H ≅ Y)
    (a : T ⟶ V) (b : T ⟶ W) (h : a ≫ f = b ≫ g)
    (h₀ : (a ≫ i) ≫ p = (b ≫ j) ≫ p)
    (t : (baseChange a).obj X ≅ (baseChange b).obj Y)
    (ht : D.transition (a ≫ i) (b ≫ j) h₀ = chartPullbackIso rfl x ≪≫ t ≪≫ (chartPullbackIso rfl y).symm) :
    (baseChange a).mapIso (descendedChartIso hf E x) ≪≫ t =
      squareComparison f a g b h G ≪≫ (baseChange b).mapIso (descendedChartIso hg E y) := by
  have ha : (a ≫ i) ≫ p = a ≫ f := (Category.assoc _ _ _).trans (congrArg (a ≫ ·) hf)
  have hb : (b ≫ j) ≫ p = b ≫ g := (Category.assoc _ _ _).trans (congrArg (b ≫ ·) hg)
  let ca := (squareComparison p (a ≫ i) f a ha G).symm
  let cb := (squareComparison p (b ≫ j) g b hb G).symm
  let e := D.transition (a ≫ i) (b ≫ j) h₀
  let e₀ := (canonicalDatum p G).transition (a ≫ i) (b ≫ j) h₀
  let Ea := (baseChange (a ≫ i)).mapIso E
  let Eb := (baseChange (b ≫ j)).mapIso E
  let ja := chartPullbackIso (rfl : a ≫ i = a ≫ i) x
  let jb := chartPullbackIso (rfl : b ≫ j = b ≫ j) y
  have hc : Ea ≪≫ e = e₀ ≪≫ Eb := Iso.ext (hE.transition _ _ h₀)
  have hj : ja ≪≫ t = e ≪≫ jb := by
    change ja ≪≫ t = D.transition (a ≫ i) (b ≫ j) h₀ ≪≫ jb
    rw [ht]
    simp only [Iso.trans_assoc, ja, jb, Iso.symm_self_id, Iso.trans_refl]
  rw [map_descendedChartIso hf E x a ha, map_descendedChartIso hg E y b hb]
  change (ca ≪≫ Ea ≪≫ ja) ≪≫ t = squareComparison f a g b h G ≪≫ cb ≪≫ Eb ≪≫ jb
  calc
    (ca ≪≫ Ea ≪≫ ja) ≪≫ t = ca ≪≫ Ea ≪≫ (e ≪≫ jb) := by simp only [Iso.trans_assoc, hj]
    _ = (ca ≪≫ e₀) ≪≫ Eb ≪≫ jb := by
      rw [← Iso.trans_assoc Ea e jb, hc]
      simp only [Iso.trans_assoc]
    _ = _ := by
      rw [compare_canonical (G := G) f g a b h ha hb h₀]
      simp only [Iso.trans_assoc, cb]

end Langlands.GroupScheme.Descent
