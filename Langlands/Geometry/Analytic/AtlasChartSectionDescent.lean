import Langlands.Geometry.Analytic.AtlasChartSections
import Langlands.Geometry.Analytic.CompatibleStrongSubatlasRefinement
import Langlands.Geometry.Analytic.StrongRefiningSourceSeparation

/-! # Descent of chart sections along a locally refining subatlas -/

noncomputable section

open CategoryTheory Set

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v w

namespace Langlands.Analytic.IndexedAffinoidAtlas.ChartSections

open PresentedAffinoidAlgebra

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  {X : Type v} [TopologicalSpace X] (a : IndexedAffinoidAtlas.{u, v, w} K X)
  (P : a.Index → Prop) (hP : a.IsLocallyRefiningSelection P)

private abbrev selectedAtlas := a.subatlas P hP

/-- Restriction to a locally refining selection keeps the selected chart values. -/
def restrictSelection : a.ChartSections →ₐ[K] (selectedAtlas a P hP).ChartSections where
  toFun s := ⟨fun i => eval i.val s, fun i j h => s.restriction_eval i.val j.val h⟩
  map_zero' := ext fun _ => rfl
  map_one' := ext fun _ => rfl
  map_add' _ _ := ext fun _ => rfl
  map_mul' _ _ := ext fun _ => rfl
  commutes' _ := ext fun _ => rfl

private theorem inclusion_chart {i j : a.Index}
    (hji : range (a.chart j) ⊆ range (a.chart i))
    {W : Domain K (a.algebra i)} (f : W ⟶ a.restrictionDomain j i hji)
    (x : BanachSpectrum W.algebra) :
    a.chart j (BanachSpectrum.comap f.restriction.toBoundedRingHom x) =
      a.chart i (W.spectrumMap x) :=
  (a.restriction_chart j i hji (f.spectrumMap x)).symm.trans
    (congrArg (a.chart i) (f.spectrumMap_over_base x))

private theorem eval_eq_of_domainInclusions (s : (selectedAtlas a P hP).ChartSections)
    {i : a.Index} (j k : {j : a.Index // P j})
    (hji : range (a.chart j.val) ⊆ range (a.chart i))
    (hki : range (a.chart k.val) ⊆ range (a.chart i))
    (W : Domain K (a.algebra i))
    (f : W ⟶ a.restrictionDomain j.val i hji)
    (g : W ⟶ a.restrictionDomain k.val i hki) :
    f.restriction (eval (a := selectedAtlas a P hP) j s) =
      g.restriction (eval (a := selectedAtlas a P hP) k s) := by
  apply eval_eq_of_mapChartChange (a := selectedAtlas a P hP) s j k W.algebra f.restriction g.restriction
  · intro x
    exact ⟨g.spectrumMap x, (inclusion_chart a hki g x).trans (inclusion_chart a hji f x).symm⟩
  · intro T η m hmj hmk α hα
    change {j : a.Index // P j} at m
    change α.comp (a.restriction m.val j.val hmj) = η.comp f.restriction at hα
    change η.comp g.restriction = α.comp (a.restriction m.val k.val hmk)
    apply a.restriction_hom_ext k.val i hki T
    calc
      _ = η.comp W.baseMap := by
        rw [BoundedAlgHom.comp_assoc]
        exact congrArg η.comp g.comp_baseMap
      _ = (η.comp f.restriction).comp (a.restriction j.val i hji) := by
        rw [BoundedAlgHom.comp_assoc]
        exact congrArg η.comp f.comp_baseMap.symm
      _ = (α.comp (a.restriction m.val j.val hmj)).comp (a.restriction j.val i hji) :=
        congrArg (fun b : BoundedAlgHom K (a.algebra j.val) T =>
          b.comp (a.restriction j.val i hji)) hα.symm
      _ = _ := by
        rw [BoundedAlgHom.comp_assoc, BoundedAlgHom.comp_assoc,
          ← a.restriction_comp m.val j.val i hmj hji (hmj.trans hji),
          ← a.restriction_comp m.val k.val i hmk hki (hmk.trans hki)]

variable (s : (selectedAtlas a P hP).ChartSections)

private def selectedFamily {i : a.Index} (c : a.FiniteSelectedChartCover P i) :
    ∀ t : Fin c.size, (c.domainCover.obj t).algebra :=
  fun t => eval (a := selectedAtlas a P hP) ⟨c.index t, c.selected t⟩ s

private theorem selectedFamily_compatible {i : a.Index} (c : a.FiniteSelectedChartCover P i) :
    c.domainCover.AlgebraCompatible (selectedFamily a P hP s c) := by
  intro t r W f g
  exact eval_eq_of_domainInclusions a P hP s ⟨c.index t, c.selected t⟩
    ⟨c.index r, c.selected r⟩ (c.subset t) (c.subset r) W f g

private def glueValue {i : a.Index} (c : a.FiniteSelectedChartCover P i) : a.algebra i :=
  c.domainCover.algebraGlue (selectedFamily a P hP s c) (selectedFamily_compatible a P hP s c)

private theorem restrict_glueValue {i : a.Index} (c : a.FiniteSelectedChartCover P i)
    (t : Fin c.size) :
    a.restriction (c.index t) i (c.subset t) (glueValue a P hP s c) =
      eval (a := selectedAtlas a P hP) ⟨c.index t, c.selected t⟩ s :=
  congrFun (c.domainCover.algebraRestrict_glue _ _) t

private def extendValue (i : a.Index) : a.algebra i :=
  glueValue a P hP s (a.finiteSelectedChartCover P hP i)

private theorem restrict_extendValue (i : a.Index) (j : {j : a.Index // P j})
    (hji : range (a.chart j.val) ⊆ range (a.chart i)) :
    a.restriction j.val i hji (extendValue a P hP s i) = eval (a := selectedAtlas a P hP) j s := by
  let c := a.finiteSelectedChartCover P hP i
  let index : Fin (c.size + 1) → a.Index := Fin.cases j.val c.index
  let c' : a.FiniteSelectedChartCover P i := {
    size := c.size + 1
    index := index
    selected := Fin.cases (motive := fun t => P (index t)) j.property c.selected
    subset := Fin.cases (motive := fun t => range (a.chart (index t)) ⊆ range (a.chart i))
      hji c.subset
    covers := by
      intro x hx
      obtain ⟨t, ht⟩ := c.covers x hx
      exact ⟨t.succ, ht⟩ }
  have h : extendValue a P hP s i = glueValue a P hP s c' := by
    apply c.domainCover.algebra_ext_of_restrict_eq
    intro t
    exact (restrict_glueValue a P hP s c t).trans (restrict_glueValue a P hP s c' t.succ).symm
  rw [h]
  exact restrict_glueValue a P hP s c' 0

/-- Glue the original selected sections separately in every parent chart.
The resulting elements satisfy every original restriction equation. -/
def extendSelection : a.ChartSections :=
  ⟨extendValue a P hP s, fun i j h => by
    apply a.algebra_ext_of_refiningSelection P hP i
    intro k hk hki
    have hc := congrArg (fun f : BoundedAlgHom K (a.algebra j) (a.algebra k) =>
      f (extendValue a P hP s j)) (a.restriction_comp k i j hki h (hki.trans h))
    change a.restriction k i hki (a.restriction i j h (extendValue a P hP s j)) =
      a.restriction k i hki (extendValue a P hP s i)
    exact hc.symm.trans ((restrict_extendValue a P hP s j ⟨k, hk⟩ (hki.trans h)).trans
      (restrict_extendValue a P hP s i ⟨k, hk⟩ hki).symm)⟩

theorem restrictSelection_extendSelection :
    restrictSelection a P hP (extendSelection a P hP s) = s := by
  apply ext
  intro i
  have he := restrict_extendValue a P hP s i.val i Subset.rfl
  rw [a.restriction_id] at he
  exact he

theorem injective_restrictSelection : Function.Injective (restrictSelection a P hP) := by
  intro s t hst
  apply ext
  intro i
  apply a.algebra_ext_of_refiningSelection P hP i
  intro j hj hji
  exact (s.restriction_eval j i hji).trans
    ((congrArg (eval (a := selectedAtlas a P hP) ⟨j, hj⟩) hst).trans
      (t.restriction_eval j i hji).symm)

/-- Locally refining subatlases recover exactly the original section algebra. -/
def refinementEquiv : a.ChartSections ≃ₐ[K] (selectedAtlas a P hP).ChartSections :=
  AlgEquiv.ofBijective (restrictSelection a P hP)
    ⟨injective_restrictSelection a P hP, fun s =>
      ⟨extendSelection a P hP s, restrictSelection_extendSelection a P hP s⟩⟩

end Langlands.Analytic.IndexedAffinoidAtlas.ChartSections

namespace Langlands.Analytic.CompatibleAtlasPresentation

open IndexedAffinoidAtlas.ChartSections

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

/-- The section functor's map of a refining subatlas inclusion is the
restriction equivalence of the selected chart families. -/
theorem chartSectionPullback_subatlasInclusion
    (A : CompatibleAtlasPresentation.{u, v, w} K) (P : A.presentation.atlas.Index → Prop)
    (hP : A.presentation.atlas.IsLocallyRefiningSelection P) :
    chartSectionPullback (A := ⟨A.presentation.subpresentation P hP⟩) (B := A)
      (A.presentation.compatibleSubatlasInclusion P hP) =
        restrictSelection A.presentation.atlas P hP := by
  let B : CompatibleAtlasPresentation.{u, v, w} K := ⟨A.presentation.subpresentation P hP⟩
  let f : B ⟶ A := A.presentation.compatibleSubatlasInclusion P hP
  apply AlgHom.ext
  intro s
  apply IndexedAffinoidAtlas.ChartSections.ext
  intro i
  have h : f.baseMap '' range (B.presentation.atlas.chart i) ⊆
      range (A.presentation.atlas.chart i.val) := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  change eval i (chartSectionPullback f s) = eval i.val s
  rw [eval_chartSectionPullback f s i i.val h]
  change A.presentation.atlas.restriction i.val i.val Subset.rfl (eval i.val s) = eval i.val s
  exact s.restriction_eval i.val i.val Subset.rfl

end Langlands.Analytic.CompatibleAtlasPresentation
