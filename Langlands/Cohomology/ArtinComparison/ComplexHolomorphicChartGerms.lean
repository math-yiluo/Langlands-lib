import Langlands.Cohomology.ArtinComparison.ComplexHolomorphicSections
import Langlands.AlgebraicGeometry.PointManifold.Analytic.AffineOpenCoordinates
import Langlands.AlgebraicGeometry.PointManifold.Analytic.RegularPointCharts
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-! # Analytic scalar functions in regular complex charts -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped ContDiff
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.AlgebraicGeometry.PointManifold

namespace Langlands.Cohomology.ArtinComparison

attribute [local instance] rationalSchemeTopology

variable {R : Over (Spec (.of ℂ))} {d : ℕ}

private theorem analyticAt_localValue_of_affine [IsAffine R.left]
    {z : (Fin d → ℂ) → RationalPoint ℂ R} {v : Fin d → ℂ}
    (hz : ContinuousAt z v)
    (h : ∀ a : Γ(R.left, ⊤), AnalyticAt ℂ (fun w => localValue R ⊤ a (z w)) v)
    {U : R.left.Opens} (a : Γ(R.left, U)) (hU : (z v).left (IsLocalRing.closedPoint ℂ) ∈ U) :
    AnalyticAt ℂ (fun w => localValue R U a (z w)) v := by
  obtain ⟨f, hfU, hf⟩ := (isAffineOpen_top R.left).exists_basicOpen_le
    (V := U) ⟨_, hU⟩ trivial
  have hf' : (z v).left (IsLocalRing.closedPoint ℂ) ∈ R.left.basicOpen f := hf
  have := (isAffineOpen_top R.left).isLocalization_basicOpen f
  obtain ⟨⟨b, ⟨_, n, rfl⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers f)
    (R.left.presheaf.map (homOfLE hfU).op a)
  refine ((h b).fun_div ((h f).pow n) (pow_ne_zero _ (localValue_ne_zero f hf'))).congr ?_
  have hmem : ∀ᶠ w in 𝓝 v, (z w).left (IsLocalRing.closedPoint ℂ) ∈ R.left.basicOpen f :=
    hz.preimage_mem_nhds ((isOpen_setOf_mem (X := R) (R.left.basicOpen f)).mem_nhds hf')
  filter_upwards [hmem] with w hw
  change localValue R ⊤ b (z w) / (localValue R ⊤ f (z w)) ^ n = localValue R U a (z w)
  rw [div_eq_iff (pow_ne_zero n (localValue_ne_zero f hw))]
  have e := congrArg (fun s => localValue R (R.left.basicOpen f) s (z w)) hb
  have e₁ : algebraMap Γ(R.left, ⊤) Γ(R.left, R.left.basicOpen f) b =
      R.left.presheaf.map (homOfLE (R.left.basicOpen_le f)).op b := rfl
  have e₂ : algebraMap Γ(R.left, ⊤) Γ(R.left, R.left.basicOpen f) (f ^ n) =
      R.left.presheaf.map (homOfLE (R.left.basicOpen_le f)).op (f ^ n) := rfl
  rw [localValue_mul, e₁, e₂, localValue_res _ _ hw, localValue_res _ _ hw,
    localValue_res _ _ hw, localValue_pow ⊤ f n trivial] at e
  exact e.symm

variable (c : PointChart R d)

/-- The point chart on the complex point space used by the holomorphic scalar sheaf. -/
def complexPointChart : OpenPartialHomeomorph (complexPoints R) (Fin d → ℂ) :=
  let _ : TopologicalSpace (RingPoint ℂ R ℂ) := schemePointTopology ℂ R ℂ
  (rationalSchemePointHomeomorph ℂ R).symm.transOpenPartialHomeomorph c.toOpenPartialHomeomorph

@[simp] theorem complexPointChart_apply (y : complexPoints R) :
    complexPointChart c y = c.toCoord ((rationalPointEquiv ℂ R).symm y) := rfl

@[simp] theorem complexPointChart_symm_apply (v : Fin d → ℂ) :
    (complexPointChart c).symm v = rationalPointEquiv ℂ R (c.ofCoord v) := rfl

@[simp] theorem complexPointChart_target :
    (complexPointChart c).target = c.chart.homeomorph.target := rfl

@[simp] theorem mem_complexPointChart_source (y : complexPoints R) :
    y ∈ (complexPointChart c).source ↔ (rationalPointEquiv ℂ R).symm y ∈ c.source := Iff.rfl

/-- Every regular value defined at the chart point pulls back to an analytic germ. -/
theorem analyticAt_complexLocalValue_ofCoord {v : Fin d → ℂ}
    (hv : v ∈ c.chart.homeomorph.target) {U : R.left.Opens} (a : Γ(R.left, U))
    (hU : (c.ofCoord v).left (IsLocalRing.closedPoint ℂ) ∈ U) :
    AnalyticAt ℂ (fun w => complexLocalValue R U a (rationalPointEquiv ℂ R (c.ofCoord w))) v := by
  let z (w : Fin d → ℂ) :=
    (rationalPointEquiv ℂ (openOver ℂ R c.U)).symm (c.chart.homeomorph.symm w)
  simp only [complexLocalValue, Equiv.symm_apply_apply, PointChart.ofCoord, localValue_comp]
  refine analyticAt_localValue_of_affine (z := z) (regularC2At_chart_symm c.chart hv).continuousAt
    (fun b => ?_) _ ((openOverι ℂ R c.U).left.mem_preimage.mpr hU)
  simpa only [localValue_top_eq, z, Equiv.apply_symm_apply] using
    ((c.chart.contDiffOn_inverse_evaluation b).contDiffAt
      (c.chart.homeomorph.open_target.mem_nhds hv)).analyticAt

/-- Analytic scalar germs on the complex scheme are analytic in a regular chart. -/
theorem analyticAt_of_isComplexAnalyticAt_ofCoord {g : complexPoints R → ℂ} {v : Fin d → ℂ}
    (hv : v ∈ c.chart.homeomorph.target)
    (hg : IsComplexAnalyticAt g (rationalPointEquiv ℂ R (c.ofCoord v))) :
    AnalyticAt ℂ (fun w => g (rationalPointEquiv ℂ R (c.ofCoord w))) v := by
  obtain ⟨U, hU, m, a, F, hF, hg⟩ := hg
  rw [Equiv.symm_apply_apply] at hU
  have ha : AnalyticAt ℂ (fun w i =>
      complexLocalValue R U (a i) (rationalPointEquiv ℂ R (c.ofCoord w))) v :=
    .pi (fun i => analyticAt_complexLocalValue_ofCoord c hv (a i) hU)
  let _ : TopologicalSpace (RingPoint ℂ R ℂ) := schemePointTopology ℂ R ℂ
  have hc : ContinuousAt (Y := complexPoints R)
      (fun w => rationalPointEquiv ℂ R (c.ofCoord w)) v :=
    (rationalSchemePointHomeomorph ℂ R).continuous.continuousAt.comp (c.continuousAt_ofCoord hv)
  change g =ᶠ[𝓝 (rationalPointEquiv ℂ R (c.ofCoord v))] fun y =>
    F (fun i => complexLocalValue R U (a i) y) at hg
  exact (hF.comp ha).congr (hc.tendsto.eventually hg.symm)

private theorem complexLocalValue_coord {p : RationalPoint ℂ R} (hp : p ∈ c.source)
    (a : AffineCoordinateRing ℂ (openOver ℂ R c.U)) :
    complexLocalValue R c.U ((sectionsCoordEquiv c.U).symm a) (rationalPointEquiv ℂ R p) =
      Analytic.regularEvaluation (rationalPointEquiv ℂ _ (c.lift p)) a := by
  simp only [complexLocalValue, Equiv.symm_apply_apply]
  change coordValue c.U a p = _
  conv_lhs => rw [← c.lift_spec hp.1]
  exact coordValue_comp c.U a (c.lift p)

/-- Analytic functions of the coordinates pull back to analytic scalar germs on the scheme. -/
theorem isComplexAnalyticAt_toCoord {F : (Fin d → ℂ) → ℂ} {p : RationalPoint ℂ R}
    (hp : p ∈ c.source) (hF : AnalyticAt ℂ F (c.toCoord p)) :
    IsComplexAnalyticAt (fun y : complexPoints R => F (c.toCoord ((rationalPointEquiv ℂ R).symm y)))
      (rationalPointEquiv ℂ R p) := by
  let a : Fin (d + d) → Γ(R.left, c.U) :=
    Fin.addCases ((sectionsCoordEquiv c.U).symm ∘ c.chart.numerator)
      ((sectionsCoordEquiv c.U).symm ∘ c.chart.denominator)
  let values (y : complexPoints R) (i : Fin (d + d)) := complexLocalValue R c.U (a i) y
  let ratios (v : Fin (d + d) → ℂ) (i : Fin d) := v (i.castAdd d) / v (i.natAdd d)
  have hnum {q : RationalPoint ℂ R} (hq : q ∈ c.source) (i : Fin d) :
      values (rationalPointEquiv ℂ R q) (i.castAdd d) =
        Analytic.regularEvaluation (rationalPointEquiv ℂ _ (c.lift q)) (c.chart.numerator i) := by
    simpa only [values, a, Fin.addCases_left, Function.comp_apply] using
      complexLocalValue_coord c hq (c.chart.numerator i)
  have hden {q : RationalPoint ℂ R} (hq : q ∈ c.source) (i : Fin d) :
      values (rationalPointEquiv ℂ R q) (i.natAdd d) =
        Analytic.regularEvaluation (rationalPointEquiv ℂ _ (c.lift q)) (c.chart.denominator i) := by
    simpa only [values, a, Fin.addCases_right, Function.comp_apply] using
      complexLocalValue_coord c hq (c.chart.denominator i)
  have heq {q : RationalPoint ℂ R} (hq : q ∈ c.source) :
      ratios (values (rationalPointEquiv ℂ R q)) = c.toCoord q := by
    funext i
    exact ((c.chart.apply_eq _ hq.2 i).trans
      (congrArg₂ (· / ·) (hnum hq i).symm (hden hq i).symm)).symm
  have hr : AnalyticAt ℂ ratios (values (rationalPointEquiv ℂ R p)) := by
    apply AnalyticAt.pi
    intro i
    let v := values (rationalPointEquiv ℂ R p)
    have h₁ : AnalyticAt ℂ (fun w : Fin (d + d) → ℂ => w (i.castAdd d)) v :=
      (ContinuousLinearMap.proj (R := ℂ) (i.castAdd d)).analyticAt v
    have h₂ : AnalyticAt ℂ (fun w : Fin (d + d) → ℂ => w (i.natAdd d)) v :=
      (ContinuousLinearMap.proj (R := ℂ) (i.natAdd d)).analyticAt v
    exact h₁.fun_div h₂ ((hden hp i).trans_ne (c.chart.denominator_ne_zero _ hp.2 i))
  have hFr : AnalyticAt ℂ (F ∘ ratios) (values (rationalPointEquiv ℂ R p)) :=
    (heq hp ▸ hF).comp hr
  refine ⟨c.U, by simpa only [Equiv.symm_apply_apply] using hp.1, d + d, a, F ∘ ratios, hFr, ?_⟩
  let _ : TopologicalSpace (RingPoint ℂ R ℂ) := schemePointTopology ℂ R ℂ
  have hc : Continuous (X := complexPoints R)
      ((rationalPointEquiv ℂ R).symm : complexPoints R → RationalPoint ℂ R) :=
    (rationalSchemePointHomeomorph ℂ R).symm.continuous
  have he : ∀ᶠ y : complexPoints R in 𝓝 (rationalPointEquiv ℂ R p),
      (rationalPointEquiv ℂ R).symm y ∈ c.source :=
    hc.continuousAt.preimage_mem_nhds
      (by simpa only [Equiv.symm_apply_apply] using c.isOpen_source.mem_nhds hp)
  filter_upwards [he] with y hy
  have eq : ratios (values y) = c.toCoord ((rationalPointEquiv ℂ R).symm y) :=
    (congrArg (fun q : RingPoint ℂ R ℂ => ratios (values q))
      ((rationalPointEquiv ℂ R).apply_symm_apply y)).symm.trans (heq hy)
  exact congrArg F eq.symm

set_option maxHeartbeats 600000 in
/-- Holomorphy is equivalent to analyticity in the coordinates of a regular chart. -/
theorem isComplexAnalyticAt_iff_of_complexPointChart {g : complexPoints R → ℂ}
    {y : complexPoints R} (hy : y ∈ (complexPointChart c).source) :
    IsComplexAnalyticAt g y ↔
      AnalyticAt ℂ (fun w => g ((complexPointChart c).symm w)) (complexPointChart c y) := by
  constructor
  · intro hg
    have hv := (complexPointChart c).map_source hy
    rw [complexPointChart_target] at hv
    have hg' : IsComplexAnalyticAt g ((complexPointChart c).symm (complexPointChart c y)) := by
      rwa [(complexPointChart c).left_inv hy]
    rw [complexPointChart_symm_apply] at hg'
    simpa only [complexPointChart_symm_apply] using
      analyticAt_of_isComplexAnalyticAt_ofCoord c hv hg'
  · intro hg
    let p : RationalPoint ℂ R := (rationalPointEquiv ℂ R).symm y
    have hp : p ∈ c.source := (mem_complexPointChart_source c y).mp hy
    have heq : (rationalPointEquiv ℂ R) p = y := (rationalPointEquiv ℂ R).apply_symm_apply y
    have hg' : AnalyticAt ℂ (fun w => g ((complexPointChart c).symm w)) (c.toCoord p) := by
      simpa only [complexPointChart_apply, p] using hg
    have h := isComplexAnalyticAt_toCoord c hp hg'
    rw [heq] at h
    simp only [← complexPointChart_apply] at h
    refine h.congr ?_
    filter_upwards [(complexPointChart c).open_source.mem_nhds hy] with z hz
    exact congrArg g ((complexPointChart c).left_inv hz)

end Langlands.Cohomology.ArtinComparison
