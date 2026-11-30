import Langlands.Geometry.Analytic.AffinoidTestSections
import Langlands.Geometry.Analytic.SemilinearSaturatedProbeCover

/-! # Point values of compatible affinoid test sections -/

noncomputable section

open CategoryTheory Set

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

namespace Langlands.Analytic.SpaceOverField.AffinoidTestSections

open CompleteUltrametricField
open CompatibleAtlasPresentation (localizationFunctor saturationFunctor)
open SemilinearAffinoidProbe

variable {K : CompleteUltrametricField.{u}} (A : K.CompatibleCategory.{u, v})

private abbrev sat : SaturatedAtlasPresentation.{u, max u v, max u v} K := saturationFunctor.obj A

private abbrev ambient : SpaceOverField.{u, v} := withField K (localizationFunctor.obj A)

/-- The affinoid test associated with an actual saturated chart. -/
def saturatedChartTest (i : (sat A).presentation.atlas.Index) : AffinoidTest (ambient A) :=
  ⟨K, (saturatedChartProbe A i).topPresentation, (saturatedChartProbe A i).arrow⟩

private theorem saturatedChartTest_point (i : (sat A).presentation.atlas.Index)
    (x : BanachSpectrum ((sat A).presentation.atlas.algebra i)) :
    underlyingMap (saturatedChartTest A i).map
      ((saturatedChartTest A i).presentation.presentation.atlas.chart
        (saturatedChartTest A i).presentation.topChart x) = (sat A).presentation.atlas.chart i x :=
  underlyingMap_saturatedChartProbe_apply A i
    ⟨(sat A).presentation.atlas.chart i x, mem_range_self x⟩

variable (s : AffinoidTestSections (ambient A))

private theorem eval_chart_at_common_point
    {i j : (sat A).presentation.atlas.Index}
    (hij : range ((sat A).presentation.atlas.chart i) ⊆ range ((sat A).presentation.atlas.chart j))
    (x : BanachSpectrum ((sat A).presentation.atlas.algebra i))
    (y : BanachSpectrum ((sat A).presentation.atlas.algebra j))
    (hxy : (sat A).presentation.atlas.chart i x = (sat A).presentation.atlas.chart j y) :
    x (eval (saturatedChartTest A i) s) = y (eval (saturatedChartTest A j) s) := by
  let P := saturatedChartTest A i
  let Q := saturatedChartTest A j
  let f : P.Hom Q := ⟨saturatedChartSubprobeMap A hij, saturatedChartSubprobeMap_comp A hij⟩
  let p := P.presentation.fieldChangingPullback Q.presentation f.val
  have hpy : BanachSpectrum.comap p x = y := by
    apply ((sat A).presentation.atlas.isEmbedding_chart j).injective
    have hspec := P.presentation.fieldChangingPullback_chart Q.presentation f.val x
    have hf := congrArg (fun k => underlyingSpaceFunctor.map k) f.property
    rw [Functor.map_comp] at hf
    have he := congrArg (fun (k : underlyingSpaceFunctor.obj P.presentation.overField ⟶
      underlyingSpaceFunctor.obj (ambient A)) =>
        k (P.presentation.presentation.atlas.chart P.presentation.topChart x)) hf
    change underlyingMap Q.map
      (underlyingMap f.val (P.presentation.presentation.atlas.chart P.presentation.topChart x)) =
        underlyingMap P.map (P.presentation.presentation.atlas.chart P.presentation.topChart x) at he
    rw [← hspec] at he
    exact (saturatedChartTest_point A j (BanachSpectrum.comap p x)).symm.trans
      (he.trans ((saturatedChartTest_point A i x).trans hxy))
  have h := eval_comp P Q f s
  change p (eval Q s) = eval P s at h
  rw [← h]
  change BanachSpectrum.comap p x (eval Q s) = y (eval Q s)
  exact congrArg (fun z : BanachSpectrum Q.presentation.topAlgebra => z (eval Q s)) hpy

private theorem chart_value_eq
    {i j : (sat A).presentation.atlas.Index}
    (x : BanachSpectrum ((sat A).presentation.atlas.algebra i))
    (y : BanachSpectrum ((sat A).presentation.atlas.algebra j))
    (hxy : (sat A).presentation.atlas.chart i x = (sat A).presentation.atlas.chart j y) :
    x (eval (saturatedChartTest A i) s) = y (eval (saturatedChartTest A j) s) := by
  obtain ⟨k, hk, z, hz⟩ := IndexedAffinoidAtlas.exists_chart_inter
    (mem_range_self x) (hxy ▸ mem_range_self y : (sat A).presentation.atlas.chart i x ∈
      range ((sat A).presentation.atlas.chart j))
  exact (eval_chart_at_common_point A s (hk.trans inter_subset_left) z x hz).symm.trans
    (eval_chart_at_common_point A s (hk.trans inter_subset_right) z y (hz.trans hxy))

private theorem exists_chart_point (x : A.presentation.space) :
    ∃ i : (sat A).presentation.atlas.Index,
      ∃ y : BanachSpectrum ((sat A).presentation.atlas.algebra i),
        (sat A).presentation.atlas.chart i y = x :=
  (sat A).presentation.atlas.exists_mem_range_chart x

/-- The absolute value of a compatible test section at an analytic point,
computed on any saturated chart through that point. -/
def absoluteValue (x : A.presentation.space) : ℝ :=
  let h := exists_chart_point A x
  h.choose_spec.choose (eval (saturatedChartTest A h.choose) s)

theorem absoluteValue_chart (i : (sat A).presentation.atlas.Index)
    (x : BanachSpectrum ((sat A).presentation.atlas.algebra i)) :
    absoluteValue A s ((sat A).presentation.atlas.chart i x) =
      x (eval (saturatedChartTest A i) s) := by
  let h := exists_chart_point A ((sat A).presentation.atlas.chart i x)
  exact chart_value_eq A s h.choose_spec.choose x h.choose_spec.choose_spec

private theorem continuousOn_range_of_comp {T R : Type*} [TopologicalSpace T] [TopologicalSpace R]
    {f : T → R} {g : R → ℝ} (hf : Topology.IsEmbedding f) (h : Continuous (g ∘ f)) :
    ContinuousOn g (range f) := by
  rw [continuousOn_iff_continuous_domRestrict]
  let e := hf.toHomeomorph
  exact (h.comp e.symm.continuous).congr fun y =>
    congrArg (fun z : range f => g z.val) (e.apply_symm_apply y)

/-- The absolute value of a compatible section is continuous on the
analytic point space. -/
theorem continuous_absoluteValue : Continuous (absoluteValue A s) := by
  apply (sat A).presentation.atlas.isNet_chartFamily.1.continuous
  rintro _ ⟨i, rfl⟩
  apply continuousOn_range_of_comp ((sat A).presentation.atlas.isEmbedding_chart i)
  let b : (sat A).presentation.atlas.algebra i := eval (saturatedChartTest A i) s
  exact (BanachSpectrum.evaluation b).continuous.congr (fun x => (absoluteValue_chart A s i x).symm)

/-- A bound on the section over any covering family of saturated charts
holds at every analytic point. -/
theorem absoluteValue_le_of_chartCover {I : Type*} (i : I → (sat A).presentation.atlas.Index)
    (hc : ∀ x : A.presentation.space, ∃ k, x ∈ range ((sat A).presentation.atlas.chart (i k)))
    {ε : ℝ} (h : ∀ k (x : BanachSpectrum ((sat A).presentation.atlas.algebra (i k))),
      x (eval (saturatedChartTest A (i k)) s) ≤ ε) :
    ∀ x, absoluteValue A s x ≤ ε := by
  intro x
  obtain ⟨k, y, rfl⟩ := hc x
  rw [absoluteValue_chart]
  exact h k y

open TopChartPresentation in
/-- In a greatest-chart presentation, the global point value reduces to
the spectrum evaluation of the whole-chart section. -/
theorem absoluteValue_ofTopAlgebra
    (P : TopChartPresentation.{u, max u v, max u v} K) (b : P.topAlgebra)
    (x : BanachSpectrum P.topAlgebra) :
    absoluteValue P.compatibleObject (ofTopAlgebra P b) (P.presentation.atlas.chart P.topChart x) =
      x b := by
  let p := P.presentation.atlas.chart P.topChart x
  obtain ⟨i, y, hy⟩ := exists_chart_point P.compatibleObject p
  let T := saturatedChartTest P.compatibleObject i
  let r := T.presentation.fieldChangingPullback P T.map
  have hr : BanachSpectrum.comap r y = x := by
    apply (P.presentation.atlas.isEmbedding_chart P.topChart).injective
    exact (T.presentation.fieldChangingPullback_chart P T.map y).trans
      ((saturatedChartTest_point P.compatibleObject i y).trans hy)
  have hv := absoluteValue_chart P.compatibleObject (ofTopAlgebra P b) i y
  change absoluteValue P.compatibleObject (ofTopAlgebra P b)
    ((sat P.compatibleObject).presentation.atlas.chart i y) = BanachSpectrum.comap r y b at hv
  exact (congrArg (absoluteValue P.compatibleObject (ofTopAlgebra P b)) hy).symm.trans
    (hv.trans (congrArg (fun z : BanachSpectrum P.topAlgebra => z b) hr))

end Langlands.Analytic.SpaceOverField.AffinoidTestSections
