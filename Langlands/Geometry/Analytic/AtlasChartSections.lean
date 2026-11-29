import Langlands.Geometry.Analytic.CompatibleStrongCategory
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Category.CommAlgCat.Basic

/-! # Sections and pullbacks on original affinoid atlases -/

noncomputable section

open CategoryTheory Set

set_option autoImplicit false

universe u v w

namespace Langlands.Analytic

variable {K : Type u} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

namespace IndexedAffinoidAtlas

open PresentedAffinoidAlgebra

variable {X : Type v} [TopologicalSpace X] (a : IndexedAffinoidAtlas.{u, v, w} K X)

/-- The algebra of tuples of original chart elements compatible under
every bounded restriction between nested charts. -/
def chartSectionSubalgebra : Subalgebra K (∀ i : a.Index, a.algebra i) where
  carrier := {s | ∀ (i j : a.Index) (h : range (a.chart i) ⊆ range (a.chart j)),
    a.restriction i j h (s j) = s i}
  zero_mem' := fun _ _ _ => map_zero _
  one_mem' := fun _ _ _ => map_one _
  add_mem' hs ht i j h := (map_add (a.restriction i j h).toAlgHom _ _).trans
    (congrArg₂ (· + ·) (hs i j h) (ht i j h))
  mul_mem' hs ht i j h := (map_mul (a.restriction i j h).toAlgHom _ _).trans
    (congrArg₂ (· * ·) (hs i j h) (ht i j h))
  algebraMap_mem' c i j h := (a.restriction i j h).toAlgHom.commutes c

/-- Families of full algebra sections on the original chart net. -/
abbrev ChartSections := ↥a.chartSectionSubalgebra

namespace ChartSections

variable {a}

@[ext]
theorem ext {s t : a.ChartSections} (h : ∀ i, s.val i = t.val i) : s = t :=
  Subtype.ext (funext h)

/-- Evaluation is the original chart component. -/
def eval (i : a.Index) : a.ChartSections →ₐ[K] a.algebra i :=
  (Pi.evalAlgHom K (fun j => a.algebra j) i).comp a.chartSectionSubalgebra.val

@[simp]
theorem eval_apply (i : a.Index) (s : a.ChartSections) : eval i s = s.val i := rfl

theorem restriction_eval (s : a.ChartSections) (i j : a.Index)
    (h : range (a.chart i) ⊆ range (a.chart j)) :
    a.restriction i j h (eval j s) = eval i s := s.property i j h

/-- The family of all restrictions of a section on a greatest chart. -/
def ofGreatestChart (t : a.Index) (ht : ∀ i, range (a.chart i) ⊆ range (a.chart t)) :
    a.algebra t →ₐ[K] a.ChartSections where
  toFun b := ⟨fun i => a.restriction i t (ht i) b, fun i j h =>
    congrArg (fun f : BoundedAlgHom K (a.algebra t) (a.algebra i) => f b)
      (a.restriction_comp i j t h (ht j) (ht i)).symm⟩
  map_zero' := ext fun _ => map_zero _
  map_one' := ext fun _ => map_one _
  map_add' _ _ := ext fun _ => map_add _ _ _
  map_mul' _ _ := ext fun _ => map_mul _ _ _
  commutes' b := ext fun i => (a.restriction i t (ht i)).toAlgHom.commutes b

/-- On a greatest-chart atlas, evaluation recovers the full chart algebra. -/
def greatestChartEquiv (t : a.Index) (ht : ∀ i, range (a.chart i) ⊆ range (a.chart t)) :
    a.ChartSections ≃ₐ[K] a.algebra t :=
  AlgEquiv.ofAlgHom (eval t) (ofGreatestChart t ht)
    (AlgHom.ext fun b => congrArg (fun f : BoundedAlgHom K (a.algebra t) (a.algebra t) => f b)
      (a.restriction_id t (ht t)))
    (AlgHom.ext fun s => ext fun i => s.restriction_eval i t (ht i))

/-- Compatible sections have equal pullbacks along a full change of charts.
The equality uses the finite cover obtained by pulling back common subcharts. -/
theorem eval_eq_of_mapChartChange (s : a.ChartSections)
    (i j : a.Index) (R : PresentedAffinoidAlgebra K)
    (φ : BoundedAlgHom K (a.algebra i) R) (ψ : BoundedAlgHom K (a.algebra j) R)
    (himage : ∀ x : BanachSpectrum R,
      a.chart i (BanachSpectrum.comap φ.toBoundedRingHom x) ∈ range (a.chart j))
    (hchange : a.IsMapChartChange i j R φ ψ) :
    φ (eval i s) = ψ (eval j s) := by
  let c := a.mapImageChartCover i j R φ himage
  let cover := c.mapPullbackCover R φ (fun x => mem_range_self x)
  apply cover.algebra_ext_of_restrict_eq
  intro k
  let D := a.restrictionDomain (c.index k) i (c.left_subset k)
  let Q := Domain.pullback φ D
  let θ := Domain.pullbackMap φ D
  have hφ : θ.comp (a.restriction (c.index k) i (c.left_subset k)) = Q.baseMap.comp φ :=
    Domain.pullbackMap_comp_baseMap φ D
  have hψ := hchange Q.algebra Q.baseMap (c.index k) (c.left_subset k) (c.right_subset k) θ hφ
  change Q.baseMap (φ (eval i s)) = Q.baseMap (ψ (eval j s))
  calc
    _ = θ (eval (c.index k) s) := by
      rw [← restriction_eval s _ i (c.left_subset k)]
      exact congrArg (fun f : BoundedAlgHom K (a.algebra i) Q.algebra => f (eval i s)) hφ.symm
    _ = _ := by
      rw [← restriction_eval s _ j (c.right_subset k)]
      exact congrArg (fun f : BoundedAlgHom K (a.algebra j) Q.algebra => f (eval j s)) hψ.symm

end ChartSections
end IndexedAffinoidAtlas

namespace CompatibleAtlasPresentation

open AffinoidAtlasPresentation
open IndexedAffinoidAtlas.ChartSections

variable {A B C : CompatibleAtlasPresentation.{u, v, w} K}

private def sectionValue (f : A ⟶ B) (i : A.presentation.atlas.Index)
    (s : B.presentation.atlas.ChartSections) : A.presentation.atlas.algebra i :=
  f.pullback i (f.toStrongHom.chosenTargetIndex i)
    (f.toStrongHom.chosenTarget_admissible i) (eval _ s)

private theorem sectionValue_eq (f : A ⟶ B) (s : B.presentation.atlas.ChartSections)
    (i : A.presentation.atlas.Index) (j : B.presentation.atlas.Index)
    (h : f.baseMap '' range (A.presentation.atlas.chart i) ⊆ range (B.presentation.atlas.chart j)) :
    sectionValue f i s = f.pullback i j h (eval j s) := by
  let k := f.toStrongHom.chosenTargetIndex i
  let hk := f.toStrongHom.chosenTarget_admissible i
  apply eval_eq_of_mapChartChange s k j (A.presentation.atlas.algebra i)
    (f.pullback i k hk) (f.pullback i j h) _ (f.coherent i k j hk h)
  intro x
  rw [f.chart_comm]
  exact h (mem_image_of_mem _ (mem_range_self x))

/-- A compatible strong morphism pulls chart sections back by the supplied
bounded chart maps. The value is independent of the admissible target chart. -/
def chartSectionPullback (f : A ⟶ B) :
    B.presentation.atlas.ChartSections →ₐ[K] A.presentation.atlas.ChartSections where
  toFun s := ⟨fun i => sectionValue f i s, fun i i' h => by
    let j := f.toStrongHom.chosenTargetIndex i'
    let hj := f.toStrongHom.chosenTarget_admissible i'
    let hi := (image_mono h).trans hj
    change A.presentation.atlas.restriction i i' h (sectionValue f i' s) = sectionValue f i s
    rw [sectionValue_eq f s i' j hj, sectionValue_eq f s i j hi]
    exact congrArg (fun p : BoundedAlgHom K (B.presentation.atlas.algebra j)
      (A.presentation.atlas.algebra i) => p (eval j s))
      (f.toStrongHom.restriction_comp_pullback i i' j h hi hj)⟩
  map_zero' := ext fun _ => map_zero _
  map_one' := ext fun _ => map_one _
  map_add' _ _ := ext fun _ => map_add _ _ _
  map_mul' _ _ := ext fun _ => map_mul _ _ _
  commutes' b := ext fun i => (f.pullback i (f.toStrongHom.chosenTargetIndex i)
    (f.toStrongHom.chosenTarget_admissible i)).toAlgHom.commutes b

theorem eval_chartSectionPullback (f : A ⟶ B) (s : B.presentation.atlas.ChartSections)
    (i : A.presentation.atlas.Index) (j : B.presentation.atlas.Index)
    (h : f.baseMap '' range (A.presentation.atlas.chart i) ⊆ range (B.presentation.atlas.chart j)) :
    eval i (chartSectionPullback f s) = f.pullback i j h (eval j s) :=
  sectionValue_eq f s i j h

@[simp]
theorem chartSectionPullback_id (A : CompatibleAtlasPresentation.{u, v, w} K) :
    chartSectionPullback (𝟙 A) = AlgHom.id K A.presentation.atlas.ChartSections := by
  apply AlgHom.ext
  intro s
  apply IndexedAffinoidAtlas.ChartSections.ext
  intro i
  have hi : (𝟙 A : A ⟶ A).baseMap '' range (A.presentation.atlas.chart i) ⊆
      range (A.presentation.atlas.chart i) := by rw [baseMap_id, ContinuousMap.coe_id, image_id]
  change eval i (chartSectionPullback (𝟙 A) s) = eval i s
  rw [eval_chartSectionPullback (𝟙 A) s i i hi]
  exact s.restriction_eval i i Subset.rfl

theorem chartSectionPullback_comp (f : A ⟶ B) (g : B ⟶ C) :
    chartSectionPullback (f ≫ g) = (chartSectionPullback f).comp (chartSectionPullback g) := by
  apply AlgHom.ext
  intro s
  apply IndexedAffinoidAtlas.ChartSections.ext
  intro i
  obtain ⟨j, hj⟩ := f.target_exists i
  obtain ⟨k, hk⟩ := g.target_exists j
  have h := f.toStrongHom.comp_admissible g.toStrongHom i j k hj hk
  change eval i (chartSectionPullback (f ≫ g) s) =
    eval i (chartSectionPullback f (chartSectionPullback g s))
  rw [eval_chartSectionPullback (f ≫ g) s i k h,
    eval_chartSectionPullback f (chartSectionPullback g s) i j hj,
    eval_chartSectionPullback g s j k hk]
  exact congrArg (fun p : BoundedAlgHom K (C.presentation.atlas.algebra k)
    (A.presentation.atlas.algebra i) => p (eval k s))
    (CompatibleStrongHom.comp_pullback f g i j k hj hk h)

/-- The contravariant algebra functor of compatible original chart sections. -/
def chartSectionFunctor : (CompatibleAtlasPresentation.{u, v, w} K)ᵒᵖ ⥤ CommAlgCat.{max u w} K where
  obj A := CommAlgCat.of K A.unop.presentation.atlas.ChartSections
  map f := CommAlgCat.ofHom (chartSectionPullback f.unop)
  map_id A := congrArg CommAlgCat.ofHom (chartSectionPullback_id A.unop)
  map_comp f g := congrArg CommAlgCat.ofHom (chartSectionPullback_comp g.unop f.unop)

end CompatibleAtlasPresentation
end Langlands.Analytic
