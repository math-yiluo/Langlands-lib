import Langlands.Analysis.SeveralComplex.HolomorphicTaylorCoefficients
import Langlands.Cohomology.ArtinComparison.ComplexHolomorphicSectionTopology

/-! # Taylor series of holomorphic stalks in regular coordinates -/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Filter Opposite Set Topology
open TopologicalSpace
open Langlands.AlgebraicGeometry.PointManifold
open Langlands.Analysis.ConvergentPowerSeries Langlands.Analysis.SeveralComplex

noncomputable section

namespace Langlands.Cohomology.ArtinComparison

variable {Y : Over (Spec (.of ℂ))} {d : ℕ} (c : PointChart Y d)
  {y : complexPoints Y} {U : Opens (complexPoints Y)}

private abbrev CenteredGerm (d : ℕ) := (𝓝 (0 : Fin d → ℂ)).Germ ℂ

private def evalGerm (d : ℕ) : convergentSubalgebra (Fin d) →+* CenteredGerm d where
  toFun F := Germ.ofFun (eval F.1)
  map_one' := Germ.coe_eq.mpr (Eventually.of_forall fun z => by
    change eval (1 : MvPowerSeries (Fin d) ℂ) z = 1
    simpa using eval_C (σ := Fin d) 1 z)
  map_zero' := Germ.coe_eq.mpr (Eventually.of_forall fun z => by
    change eval (0 : MvPowerSeries (Fin d) ℂ) z = 0
    simpa using eval_C (σ := Fin d) 0 z)
  map_add' F G := Germ.coe_eq.mpr (F.2.eval_add_eventuallyEq G.2)
  map_mul' F G := Germ.coe_eq.mpr (F.2.eval_mul_eventuallyEq G.2)

private theorem evalGerm_injective : Function.Injective (evalGerm d) := by
  intro F G h
  exact Subtype.ext (F.2.eq_of_eval_eventuallyEq G.2 (Germ.coe_eq.mp h))

private def extendSection (f : complexHolomorphicSections Y U) (x : complexPoints Y) : ℂ := by
  classical
  exact if hx : x ∈ U then f.1 ⟨x, hx⟩ else 0

private theorem extendSection_of_mem (f : complexHolomorphicSections Y U) (hx : y ∈ U) :
    extendSection f y = f.1 ⟨y, hx⟩ := dite_eq_left hx

private theorem analyticAt_extendSection (hy : y ∈ (complexPointChart c).source)
    (hyU : y ∈ U) (f : complexHolomorphicSections Y U) :
    AnalyticAt ℂ (fun w => extendSection f ((complexPointChart c).symm w))
      (complexPointChart c y) := by
  apply (isComplexAnalyticAt_iff_of_complexPointChart c hy).mp
  obtain ⟨g, hg, he⟩ := f.2 ⟨y, hyU⟩
  apply hg.congr
  filter_upwards [he, U.isOpen.mem_nhds hyU] with z hz hzU
  exact (extendSection_of_mem f hzU).trans (hz hzU) |>.symm

private def fromChartCenter (y : complexPoints Y) (z : Fin d → ℂ) : complexPoints Y :=
  (complexPointChart c).symm (complexPointChart c y + z)

private theorem tendsto_add_chart (y : complexPoints Y) :
    Tendsto (fun z => complexPointChart c y + z) (𝓝 0) (𝓝 (complexPointChart c y)) := by
  have h : Continuous fun z => complexPointChart c y + z := continuous_const.add continuous_id
  simpa using (h.continuousAt (x := 0)).tendsto

private theorem fromChartCenter_tendsto (hy : y ∈ (complexPointChart c).source) :
    Tendsto (fromChartCenter c y) (𝓝 0) (𝓝 y) :=
  ((complexPointChart c).tendsto_symm hy).comp (tendsto_add_chart c y)

private theorem toChartCenter_tendsto (hy : y ∈ (complexPointChart c).source) :
    Tendsto (fun p => complexPointChart c p - complexPointChart c y) (𝓝 y) (𝓝 0) := by
  have h : ContinuousAt (fun p => complexPointChart c p - complexPointChart c y) y :=
    ((complexPointChart c).continuousAt hy).sub continuousAt_const
  simpa using h.tendsto

private def sectionChartGerm (hy : y ∈ (complexPointChart c).source) (hyU : y ∈ U) :
    complexHolomorphicSections Y U →+* CenteredGerm d where
  toFun f := Germ.ofFun (extendSection f ∘ fromChartCenter c y)
  map_one' := Germ.coe_eq.mpr <| by
    filter_upwards [(fromChartCenter_tendsto c hy).eventually (U.isOpen.mem_nhds hyU)] with z hz
    rw [Function.comp_apply, extendSection_of_mem _ hz]
    rfl
  map_zero' := Germ.coe_eq.mpr <| by
    filter_upwards [(fromChartCenter_tendsto c hy).eventually (U.isOpen.mem_nhds hyU)] with z hz
    rw [Function.comp_apply, extendSection_of_mem _ hz]
    rfl
  map_add' f g := Germ.coe_eq.mpr <| by
    filter_upwards [(fromChartCenter_tendsto c hy).eventually (U.isOpen.mem_nhds hyU)] with z hz
    simp only [Function.comp_apply, extendSection_of_mem _ hz]
    rfl
  map_mul' f g := Germ.coe_eq.mpr <| by
    filter_upwards [(fromChartCenter_tendsto c hy).eventually (U.isOpen.mem_nhds hyU)] with z hz
    simp only [Function.comp_apply, extendSection_of_mem _ hz]
    rfl

private def chartGermCocone (hy : y ∈ (complexPointChart c).source) :
    Cocone ((OpenNhds.inclusion y).op ⋙ complexHolomorphicPresheaf Y) where
  pt := CommRingCat.of (CenteredGerm d)
  ι :=
    { app U := CommRingCat.ofHom (sectionChartGerm c hy U.unop.2)
      naturality U V i := by
        ext f
        change Germ.ofFun (extendSection (complexHolomorphicRestrict
          ((OpenNhds.inclusion y).map i.unop) f) ∘ fromChartCenter c y) =
          Germ.ofFun (extendSection f ∘ fromChartCenter c y)
        apply Germ.coe_eq.mpr
        have hVU := leOfHom ((OpenNhds.inclusion y).map i.unop)
        filter_upwards [(fromChartCenter_tendsto c hy).eventually
          (V.unop.1.isOpen.mem_nhds V.unop.2)] with z hz
        exact (extendSection_of_mem (complexHolomorphicRestrict _ f) hz).trans
          (extendSection_of_mem f (hVU hz)).symm }

private def stalkChartGerm (hy : y ∈ (complexPointChart c).source) :
    (complexHolomorphicPresheaf Y).stalk y →+* CenteredGerm d :=
  (colimit.desc _ (chartGermCocone c hy)).hom

private theorem stalkChartGerm_germ (hy : y ∈ (complexPointChart c).source)
    (hyU : y ∈ U) (f : complexHolomorphicSections Y U) :
    stalkChartGerm c hy ((complexHolomorphicPresheaf Y).germ U y hyU f) =
      Germ.ofFun (extendSection f ∘ fromChartCenter c y) :=
  ConcreteCategory.congr_hom (colimit.ι_desc (chartGermCocone c hy) (op ⟨U, hyU⟩)) f

private theorem stalkChartGerm_injective (hy : y ∈ (complexPointChart c).source) :
    Function.Injective (stalkChartGerm c hy) := by
  intro s t hst
  let S := complexHolomorphicPresheaf Y
  obtain ⟨U, hyU, f, rfl⟩ := S.exists_germ_eq s
  obtain ⟨V, hyV, g, rfl⟩ := S.exists_germ_eq t
  have hfg := Germ.coe_eq.mp ((stalkChartGerm_germ c hy hyU f).symm.trans
    (hst.trans (stalkChartGerm_germ c hy hyV g)))
  have he : extendSection f =ᶠ[𝓝 y] extendSection g := by
    filter_upwards [(toChartCenter_tendsto c hy).eventually hfg,
      (complexPointChart c).eventually_left_inverse hy] with z hz hi
    simpa only [Function.comp_apply, fromChartCenter, add_sub_cancel, hi] using hz
  obtain ⟨W₀, hW₀, ho, hyW₀⟩ := eventually_nhds_iff.mp he
  let W : Opens (complexPoints Y) := ⟨W₀ ∩ ((U : Set _) ∩ V), ho.inter (U.isOpen.inter V.isOpen)⟩
  refine S.germ_ext W ⟨hyW₀, hyU, hyV⟩ (homOfLE fun _ hw => hw.2.1)
    (homOfLE fun _ hw => hw.2.2) ?_
  apply Subtype.ext
  funext z
  have hz := hW₀ z.1 z.2.1
  exact (extendSection_of_mem f z.2.2.1).symm.trans
    (hz.trans (extendSection_of_mem g z.2.2.2))

private theorem range_stalkChartGerm (hy : y ∈ (complexPointChart c).source) :
    (stalkChartGerm c hy).range = (evalGerm d).range := by
  ext h
  constructor
  · rintro ⟨s, rfl⟩
    obtain ⟨U, hyU, f, rfl⟩ := (complexHolomorphicPresheaf Y).exists_germ_eq s
    refine ⟨analyticTaylor (analyticAt_extendSection c hy hyU f), ?_⟩
    exact (Germ.coe_eq.mpr (eval_analyticTaylor (analyticAt_extendSection c hy hyU f))).trans
      (stalkChartGerm_germ c hy hyU f).symm
  · rintro ⟨F, rfl⟩
    let e := complexPointChart c
    let g (p : complexPoints Y) := eval (F : MvPowerSeries (Fin d) ℂ) (e p - e y)
    have hg : ∀ᶠ p in 𝓝 y, IsComplexAnalyticAt g p := by
      filter_upwards [e.open_source.mem_nhds hy,
        (toChartCenter_tendsto c hy).eventually F.2.analyticAt.eventually_analyticAt] with p hp hA
      apply (isComplexAnalyticAt_iff_of_complexPointChart c hp).mpr
      have hs : AnalyticAt ℂ (fun w : Fin d → ℂ => w - e y) (e p) :=
        analyticAt_id.sub analyticAt_const
      change AnalyticAt ℂ (eval F.1) (e p - e y) at hA
      have hAs := hA.comp_of_eq hs rfl
      refine hAs.congr ?_
      filter_upwards [e.eventually_right_inverse' hp] with w hw
      change eval F.1 (w - e y) = eval F.1 (e (e.symm w) - e y)
      rw [hw]
    obtain ⟨U₀, hU₀, ho, hyU₀⟩ := eventually_nhds_iff.mp hg
    let U : Opens (complexPoints Y) := ⟨U₀, ho⟩
    let f : complexHolomorphicSections Y U :=
      ⟨g ∘ Subtype.val, fun p => ⟨g, hU₀ p.1 p.2, Eventually.of_forall fun _ _ => rfl⟩⟩
    refine ⟨(complexHolomorphicPresheaf Y).germ U y hyU₀ f, ?_⟩
    rw [stalkChartGerm_germ]
    apply Germ.coe_eq.mpr
    filter_upwards [(fromChartCenter_tendsto c hy).eventually (U.isOpen.mem_nhds hyU₀),
      (tendsto_add_chart c y).eventually (e.eventually_right_inverse' hy)] with z hz he
    rw [Function.comp_apply, extendSection_of_mem _ hz]
    change eval F.1 (e (e.symm (e y + z)) - e y) = eval F.1 z
    rw [he, add_sub_cancel_left]

/-- In regular coordinates centered at a point, the holomorphic stalk is the
ring of convergent power series. -/
def complexHolomorphicStalkTaylor (hy : y ∈ (complexPointChart c).source) :
    (complexHolomorphicPresheaf Y).stalk y ≃+* convergentSubalgebra (Fin d) :=
  (RingEquiv.ofLeftInverse (Function.leftInverse_invFun (stalkChartGerm_injective c hy))).trans
    ((RingEquiv.subringCongr (range_stalkChartGerm c hy)).trans
      (RingEquiv.ofLeftInverse (Function.leftInverse_invFun (evalGerm_injective (d := d)))).symm)

private theorem evalGerm_stalkTaylor (hy : y ∈ (complexPointChart c).source)
    (s : (complexHolomorphicPresheaf Y).stalk y) :
    evalGerm d (complexHolomorphicStalkTaylor c hy s) = stalkChartGerm c hy s := by
  let E := RingEquiv.ofLeftInverse (Function.leftInverse_invFun (evalGerm_injective (d := d)))
  change evalGerm d (E.symm _) = _
  rw [← RingEquiv.ofLeftInverse_apply (h := Function.leftInverse_invFun (evalGerm_injective (d := d)))]
  change (E (E.symm _) : CenteredGerm d) = _
  rw [RingEquiv.apply_symm_apply]
  rfl

/-- The Taylor coefficients of the germ of a scalar section on a chart open
are continuous for the compact-open topology on sections. -/
theorem continuous_complexHolomorphicStalkTaylorCoeff
    (hU : (U : Set _) ⊆ (complexPointChart c).source) (hyU : y ∈ U) (α : Fin d →₀ ℕ) :
    Continuous fun f : complexHolomorphicContinuousSections Y U =>
      MvPowerSeries.coeff α
        (complexHolomorphicStalkTaylor c (hU hyU)
          ((complexHolomorphicPresheaf Y).germ U y hyU
            ((complexHolomorphicContinuousSectionEquiv Y U).symm f))).1 := by
  let e := complexPointChart c
  let w : e '' (U : Set _) := ⟨e y, mem_image_of_mem e hyU⟩
  let E := complexHolomorphicSectionsChartEquiv c hU
  have ho := isOpen_complexPointChart_image c hU
  convert (continuous_holomorphicTaylorCoeff ho w α).comp E.continuous using 1
  funext f
  apply congrArg (fun F : convergentSubalgebra (Fin d) => MvPowerSeries.coeff α F.1)
  apply evalGerm_injective
  rw [evalGerm_stalkTaylor, stalkChartGerm_germ]
  apply Germ.coe_eq.mpr
  have hEval := eval_analyticTaylor (analyticAt_of_differentiableOn ho (E f).2 w.2)
  filter_upwards [hEval, (tendsto_add_chart c y).eventually (ho.mem_nhds w.2),
    (fromChartCenter_tendsto c (hU hyU)).eventually (U.isOpen.mem_nhds hyU)] with z hz hw hU'
  change extendSection _ (fromChartCenter c y z) = eval _ z
  rw [hz, extendZero_of_mem _ hw, extendSection_of_mem _ hU']
  rfl

end Langlands.Cohomology.ArtinComparison
