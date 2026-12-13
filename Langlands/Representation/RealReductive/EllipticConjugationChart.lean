import Langlands.Representation.RealReductive.EllipticConjugationDifferential
import Mathlib.MeasureTheory.Function.Jacobian

/-! # A local change of variables with parameters -/

noncomputable section

open MeasureTheory Set Metric Filter
open scoped ENNReal NNReal Topology ContDiff
set_option autoImplicit false

namespace Langlands.RealReductive.EllipticConjugation

variable {E T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]

private theorem chart_bound (F : T × E → E) (t : T) (hc : ContDiffAt ℝ 1 F (t,0))
    (h : ∀ X, fderiv ℝ (fun x => F (t,x)) 0 X = 0 → X = 0) :
    ∃ (c : ℝ), 0 < c ∧ ∃ N ∈ 𝓝 t, ∃ U ∈ 𝓝 (0 : E), ∀ s ∈ N,
      InjOn (fun x => F (s,x)) U ∧ ∀ x ∈ U, DifferentiableAt ℝ (fun z => F (s,z)) x ∧
        c ≤ |(fderiv ℝ (fun z => F (s,z)) x).det| := by
  let d := fderiv ℝ F
  let L (p : T × E) := (d p).comp (ContinuousLinearMap.inr ℝ T E)
  have he (s : T) (x : E) (hd : DifferentiableAt ℝ F (s,x)) :
      HasFDerivAt (fun z => F (s,z)) (L (s,x)) x :=
    hd.hasFDerivAt.comp x (hasFDerivAt_prodMk_right _ _)
  have hd := (hc.differentiableAt one_ne_zero).hasFDerivAt
  rw [(he t 0 hd.differentiableAt).fderiv] at h
  have hi : Function.Injective (L (t,0)) := by
    intro a b hab
    exact sub_eq_zero.mp (h _ (by rw [map_sub, hab, sub_self]))
  have hn : (L (t,0)).det ≠ 0 := by
    exact (LinearMap.isUnit_det _ ((LinearMap.isUnit_iff_ker_eq_bot (L (t,0)).toLinearMap).mpr
      (LinearMap.ker_eq_bot.mpr hi))).ne_zero
  let D := (ContinuousLinearMap.fst ℝ T E).prod (d (t,0))
  have hD : Function.Injective D := by
    rintro ⟨a,b⟩ ⟨x,y⟩ heq
    have hax : a = x := congrArg Prod.fst heq
    subst x
    have he' : d (t,0) (a,b) = d (t,0) (a,y) := congrArg Prod.snd heq
    have hby : b = y := sub_eq_zero.mp (h _ (by
      change d (t,0) (0,b-y) = 0
      simpa using (show d (t,0) ((a,b)-(a,y)) = 0 by rw [map_sub, he', sub_self])))
    rw [hby]
  let e := (LinearEquiv.ofBijective D.toLinearMap
    ⟨hD, LinearMap.injective_iff_surjective.mp hD⟩).toContinuousLinearEquiv
  have hd' : HasFDerivAt (fun p => (p.1, F p)) (e : T × E →L[ℝ] T × E) (t,0) :=
    (ContinuousLinearMap.fst ℝ T E).hasFDerivAt.prodMk hd
  have hc' : ContDiffAt ℝ 1 (fun p : T × E => (p.1, F p)) (t,0) := contDiffAt_fst.prodMk hc
  let W := hc'.toOpenPartialHomeomorph _ hd' one_ne_zero
  have hw : W.source ∈ 𝓝 (t,0) := W.open_source.mem_nhds
    (hc'.mem_toOpenPartialHomeomorph_source hd' one_ne_zero)
  have hL : ContinuousAt L (t,0) := (hc.continuousAt_fderiv one_ne_zero).clm_comp continuousAt_const
  have hdet := (ContinuousLinearMap.continuous_det.continuousAt.comp hL).abs
  obtain ⟨c,hc₀,hc₁⟩ := exists_between (abs_pos.mpr hn)
  have hall := inter_mem hw (hc.eventually (by simp) |>.and (hdet.eventually
    (lt_mem_nhds hc₁)))
  obtain ⟨N,hN,U,hU,hs⟩ := mem_nhds_prod_iff.mp hall
  refine ⟨c,hc₀,N,hN,U,hU, fun s hs' => ⟨?_,?_⟩⟩
  · intro x hx y hy heq
    exact congrArg Prod.snd (W.injOn (hs (mk_mem_prod hs' hx)).1 (hs (mk_mem_prod hs' hy)).1
      (show (s,F (s,x)) = (s,F (s,y)) from congrArg (Prod.mk s) heq))
  · intro x hx
    obtain ⟨hc₂,hl⟩ := (hs (mk_mem_prod hs' hx)).2
    have he' := he s x (hc₂.differentiableAt one_ne_zero)
    exact ⟨he'.differentiableAt, he'.fderiv.symm ▸ le_of_lt hl⟩

section Integration

variable [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsAddHaarMeasure]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

/-- Average the coordinate change over small right translations. -/
private theorem integrate_chart (e : E → G) (he : Continuous e) (V : Set G)
    (hV : IsCompact V) (hv : V ∈ 𝓝 1) (c : ℝ) (hc : 0 < c) :
    ∃ B : ℝ≥0, ∀ U : Set E, MeasurableSet U → ∀ f : E → G,
      (∀ v ∈ V, ∃ F : E → E, InjOn F U ∧ ∀ x ∈ U, DifferentiableAt ℝ F x ∧
        c ≤ |(fderiv ℝ F x).det| ∧ F x ∈ closedBall 0 1 ∧ e (F x) * v = f x) →
      ∀ w : G → ℝ≥0∞, Measurable w →
        (∫⁻ x in U, w (f x) ∂ν) ≤ B * ∫⁻ g, w g ∂μ := by
  let K := closedBall (0 : E) 1
  have hK := (isCompact_closedBall (0 : E) 1).measure_lt_top (μ := ν)
  let a := μ V * ENNReal.ofReal c
  have ha : a ≠ 0 := mul_ne_zero (Measure.measure_pos_of_mem_nhds μ hv).ne' (ENNReal.ofReal_pos.mpr hc).ne'
  have ha' : a ≠ ⊤ := ENNReal.mul_ne_top hV.measure_lt_top.ne ENNReal.ofReal_ne_top
  refine ⟨(a⁻¹ * ν K).toNNReal, fun U hU f hf w hw => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr ha) hK.ne), mul_assoc]
  apply le_trans (b := a⁻¹ * (a * ∫⁻ x in U, w (f x) ∂ν))
  · rw [← mul_assoc, ENNReal.inv_mul_cancel ha ha', one_mul]
  apply mul_le_mul_right
  let I := ∫⁻ x in U, w (f x) ∂ν
  have hbound (v) (hv' : v ∈ V) : ENNReal.ofReal c * I ≤ ∫⁻ z in K, w (e z * v) ∂ν := by
    obtain ⟨F,hi,hd⟩ := hf v hv'
    have hsub : F '' U ⊆ K := image_subset_iff.mpr fun x hx => (hd x hx).2.2.1
    have H := lintegral_image_eq_lintegral_abs_det_fderiv_mul (f' := fderiv ℝ F)
      ν hU (fun x hx => (hd x hx).1.hasFDerivAt.hasFDerivWithinAt) hi (fun z => w (e z * v))
    refine le_trans ?_ (lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl)
    rw [H]
    refine (lintegral_const_mul_le _ _).trans (setLIntegral_mono' hU fun x hx => ?_)
    rw [(hd x hx).2.2.2]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hd x hx).2.1) _
  have hm : Measurable (Function.uncurry (fun v z => w (e z * v))) :=
    hw.comp ((he.comp continuous_snd).mul continuous_fst).measurable
  have : IsFiniteMeasure (μ.restrict V) := ⟨by rw [Measure.restrict_apply_univ]; exact hV.measure_lt_top⟩
  calc
    a * I = ∫⁻ _ in V, ENNReal.ofReal c * I ∂μ := by
      rw [setLIntegral_const, mul_comm _ (μ V), ← mul_assoc]
    _ ≤ ∫⁻ v in V, ∫⁻ z in K, w (e z * v) ∂ν ∂μ := setLIntegral_mono hm.lintegral_prod_right hbound
    _ = ∫⁻ z in K, ∫⁻ v in V, w (e z * v) ∂μ ∂ν := lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ _ in K, ∫⁻ g, w g ∂μ ∂ν := by
      apply lintegral_mono
      intro z
      exact (setLIntegral_le_lintegral _ _).trans (lintegral_mul_left_eq_self w (e z)).le
    _ = _ := by rw [setLIntegral_const, mul_comm]

end Integration

open Langlands.LinearLieGroup NormedSpace

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A

local notation "𝔤" => R.lieAlgebra
local notation "EndL" => (𝔤 →L[ℝ] 𝔤)
local notation "PairL" => (EndL × EndL)
local notation "ι" => R.lieAlgebra.toSubmodule.subtypeL
local notation "π" => subspaceProj R.lieAlgebra.toSubmodule
local notation "valG" => fun g : G => ((R.toUnits g : Aˣ) : A)

private def coords (q : (PairL × A) × 𝔤) : 𝔤 :=
  π ((expPartialHomeomorph A).symm
    (exp (ι (q.1.1.1 q.2)) * exp (ι q.2) * exp (ι (q.1.1.2 q.2)) * q.1.2))

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 800000 in
private theorem coords_smooth (t : PairL) : ContDiffAt ℝ 1 (coords R) ((t,1),0) := by
  let m (q : (PairL × A) × 𝔤) :=
    exp (ι (q.1.1.1 q.2)) * exp (ι q.2) * exp (ι (q.1.1.2 q.2)) * q.1.2
  have hm : ContDiff ℝ 1 m := by
    have he := (contDiff_exp A (n := 1)).comp (ι).contDiff
    have hf : ContDiff ℝ 1 (Prod.fst : (PairL × A) × 𝔤 → PairL × A) := contDiff_fst
    exact (((he.comp (hf.fst.fst.clm_apply contDiff_snd)).mul
      (he.comp contDiff_snd)).mul (he.comp (hf.fst.snd.clm_apply contDiff_snd))).mul
        hf.snd
  have hl : ContDiffAt ℝ 1 (expPartialHomeomorph A).symm (m ((t,1),0)) := by
    simp only [m, map_zero, exp_zero, mul_one]
    exact (contDiffOn_expPartialHomeomorph_symm A).contDiffAt
      ((expPartialHomeomorph A).open_target.mem_nhds (one_mem_expPartialHomeomorph_target A))
  exact (π).contDiff.contDiffAt.comp _ (hl.comp _ hm.contDiffAt)

set_option maxHeartbeats 600000 in
private theorem coords_deriv (t : PairL) (U : 𝔤) :
    fderiv ℝ (fun x => coords R ((t,1),x)) 0 U = t.1 U + U + t.2 U := by
  have he (L : 𝔤 →L[ℝ] A) : HasFDerivAt (fun x => exp (L x)) L 0 := by
    have h : HasFDerivAt exp (1 : A →L[ℝ] A) (L 0) := by rw [map_zero]; exact hasFDerivAt_exp_zero
    exact (h.comp 0 L.hasFDerivAt).congr_fderiv (by ext; simp)
  let m (x : 𝔤) := exp (ι (t.1 x)) * exp (ι x) * exp (ι (t.2 x))
  have hd : HasFDerivAt m ((ι).comp t.1 + ι + (ι).comp t.2) 0 := by
    have H := ((he ((ι).comp t.1)).mul' (he ι)).mul' (he ((ι).comp t.2))
    refine H.congr_fderiv ?_
    simp only [Pi.mul_apply, map_zero, exp_zero, one_mul, MulOpposite.op_one, one_smul]
    rw [add_comm, add_comm (ι)]
  have hl : HasFDerivAt (expPartialHomeomorph A).symm (1 : A →L[ℝ] A) (m 0) := by
    simp only [m, map_zero, exp_zero, mul_one]
    exact hasFDerivAt_expSymm_one
  have h := (π).hasFDerivAt.comp (0 : 𝔤) (hl.comp 0 hd)
  simp only [coords, mul_one]
  change fderiv ℝ (π ∘ (expPartialHomeomorph A).symm ∘ m) 0 U = _
  rw [h.fderiv]
  simp [subspaceProj_coe]
  exact subspaceProj_coe _ _

private def triple (t : PairL) (U : 𝔤) := R.exp (t.1 U) * R.exp U * R.exp (t.2 U)

private theorem coords_eq (t : PairL) (v : G) (U : 𝔤) :
    coords R ((t,valG v),U) = R.expChart 1 (triple R t U * v) := by
  have heq (g : G) : R.expChart 1 g = π ((expPartialHomeomorph A).symm (valG g)) := by
    change π ((expPartialHomeomorph A).symm (((((R.toUnits.rangeRestrict 1)⁻¹ *
      R.toUnits.rangeRestrict g : R.toUnits.range) : Aˣ) : A))) = _
    rw [map_one, inv_one, one_mul]
    rfl
  rw [heq]
  simp only [triple, map_mul, Units.val_mul, R.coe_toUnits_exp]
  rfl

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

private local instance : MeasurableSpace 𝔤 := borel 𝔤
private local instance : BorelSpace 𝔤 := ⟨rfl⟩

variable (ν : Measure R.lieAlgebra) [ν.IsAddHaarMeasure]

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 100000 in
private theorem local_change (t : PairL) (ht : ∀ X, t.1 X + X + t.2 X = 0 → X = 0) :
    ∃ N ∈ 𝓝 t, ∃ U ∈ 𝓝 (0 : 𝔤), MeasurableSet U ∧ ∃ B : ℝ≥0, ∀ s ∈ N,
      MapsTo (triple R s) U (R.exp '' closedBall 0 1) ∧
      ∀ w : G → ℝ≥0∞, Measurable w →
        (∫⁻ x in U, w (triple R s x) ∂ν) ≤ B * ∫⁻ g, w g ∂μ := by
  let := R.secondCountableTopology
  let := R.locallyCompactSpace
  let := R.t2Space
  obtain ⟨c,hc,N,hN,U,hU,hb⟩ := chart_bound (coords R) (t,1) (coords_smooth R t)
    (by intro X; rw [coords_deriv]; exact ht X)
  let a (p : PairL × G) := (p.1, valG (p.2⁻¹))
  have ha : Continuous a := continuous_fst.prodMk
    (Units.continuous_val.comp (R.isEmbedding.continuous.comp continuous_snd.inv))
  have ha₁ : a (t,1) = (t,1) := by simp [a]
  have haN := ha.continuousAt.preimage_mem_nhds (show N ∈ 𝓝 (a (t,1)) by rwa [ha₁])
  let f (q : (PairL × G) × 𝔤) := triple R q.1.1 q.2 * q.1.2⁻¹
  have hf : Continuous f := by
    unfold f triple
    exact (((R.continuous_exp.comp (continuous_fst.fst.fst.clm_apply continuous_snd)).mul
      (R.continuous_exp.comp continuous_snd)).mul
      (R.continuous_exp.comp (continuous_fst.fst.snd.clm_apply continuous_snd))).mul
      continuous_fst.snd.inv
  have hf₁ : f ((t,1),0) = 1 := by simp [f,triple]
  let e := R.expChart 1
  have h₁ : (1 : G) ∈ e.source := R.expChartedSpace.mem_chart_source _
  have he₁ : e 1 = 0 := by
    have H := coords_eq R t 1 0
    simpa [coords, triple, expPartialHomeomorph_symm_one, e] using H.symm
  have hgood : e.source ∩ e ⁻¹' closedBall 0 1 ∈ 𝓝 (f ((t,1),0)) := by
    rw [hf₁]
    exact inter_mem (e.open_source.mem_nhds h₁) ((e.continuousAt h₁).preimage_mem_nhds
      (by rw [he₁]; exact closedBall_mem_nhds _ zero_lt_one))
  obtain ⟨W,hW,U',hU',hgood'⟩ := mem_nhds_prod_iff.mp (hf.continuousAt.preimage_mem_nhds hgood)
  obtain ⟨N',hN',V,hV,hsub⟩ := mem_nhds_prod_iff.mp (inter_mem hW haN)
  obtain ⟨V',hV',hv,hV'V⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hV)
  obtain ⟨B,hB⟩ := integrate_chart ν μ R.exp R.continuous_exp V' hV'
    (mem_interior_iff_mem_nhds.mp hv) c hc
  let U₀ := interior (U ∩ U')
  have hU₀ : MeasurableSet U₀ := isOpen_interior.measurableSet
  refine ⟨N',hN',U₀,interior_mem_nhds.mpr (inter_mem hU hU'),hU₀,B,fun s hs => ?_⟩
  have he (v) (hv' : v ∈ V') (x) (hx : x ∈ U₀) :
      coords R (a (s,v),x) ∈ closedBall 0 1 ∧ R.exp (coords R (a (s,v),x)) * v = triple R s x := by
    have H := hgood' (mk_mem_prod (hsub (mk_mem_prod hs (interior_subset (hV'V hv')))).1
      (interior_subset hx).2)
    dsimp only [a]
    rw [coords_eq]
    refine ⟨H.2, ?_⟩
    have he' := (R.expChart 1).left_inv (show triple R s x * v⁻¹ ∈ e.source from H.1)
    rw [R.expChart_symm_apply, one_mul] at he'
    rw [he', inv_mul_cancel_right]
  constructor
  · intro x hx
    obtain ⟨hz,he'⟩ := he 1 (interior_subset hv) x hx
    exact ⟨_,hz,by rwa [mul_one] at he'⟩
  · apply hB U₀ hU₀
    intro v hv'
    obtain ⟨hi,hd⟩ := hb _ (hsub (mk_mem_prod hs (interior_subset (hV'V hv')))).2
    have hu : U₀ ⊆ U := interior_subset.trans inter_subset_left
    exact ⟨_,hi.mono hu,fun x hx => ⟨(hd x (hu hx)).1,(hd x (hu hx)).2,he v hv' x hx⟩⟩

open scoped Pointwise

private def param (D : EndL) (z : G × EndL) : PairL :=
  (-((R.adjoint z.1⁻¹).toLinearMap.toContinuousLinearMap), z.2.comp D)

omit [MeasurableSpace G] [BorelSpace G] in
private theorem param_continuous (D : EndL) : Continuous (param R D) := by
  refine Continuous.prodMk (continuous_clm_apply.mpr fun X => ?_) (continuous_snd.clm_comp continuous_const)
  change Continuous (fun z : G × EndL => - R.adjoint z.1⁻¹ X)
  apply Continuous.neg
  apply Topology.IsEmbedding.subtypeVal.continuous_iff.mpr
  simp only [Function.comp_def, R.coe_adjoint_apply]
  have hg := R.isEmbedding.continuous.comp
    (continuous_fst.inv : Continuous (fun z : G × EndL => z.1⁻¹))
  exact (((Units.continuous_val.comp hg).mul continuous_const).mul (Units.continuous_val.comp hg.inv))

omit [MeasurableSpace G] [BorelSpace G] in
private theorem triple_eq (D P : EndL) (y x : G) (X : 𝔤) :
    x⁻¹ * (y * triple R (param R D (y,P)) X) * x =
      ((R.exp X * x)⁻¹ * y * (R.exp X * x)) * (x⁻¹ * R.exp (P (D X)) * x) := by
  change x⁻¹ * (y * (R.exp (-R.adjoint y⁻¹ X) * R.exp X * R.exp (P (D X)))) * x = _
  rw [← map_neg, R.exp_adjoint_eq, R.exp_neg]
  group

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- A common neighbourhood for averaging conjugates of all points in a compact
family with compact centralizers. The test only needs right compact invariance. -/
theorem average_bound (C : Set G) (hC : IsCompact C)
    (hc : ∀ y ∈ C, IsCompact (Subgroup.centralizer ({y} : Set G) : Set G)) :
    ∃ T : Set G, IsCompact T ∧ ∃ U ∈ 𝓝 (0 : 𝔤), IsCompact U ∧ ∃ B : ℝ≥0,
      ∀ y ∈ C, ∀ x : G, ∀ w : G → ℝ≥0∞, Measurable w →
        (∀ g : G, ∀ k ∈ R.maximalCompact, w (g * k) = w g) →
        (∫⁻ X in U, w ((R.exp X * x)⁻¹ * y * (R.exp X * x)) ∂ν) ≤
          B * ∫⁻ g in T, w (x⁻¹ * g * x) ∂μ := by
  let := R.t2Space
  let := R.secondCountableTopology
  obtain ⟨S,hS,hx,hD⟩ := exists_corrections R
  let T := C * (R.exp '' closedBall 0 1)
  have hT : IsCompact T := hC.mul ((isCompact_closedBall _ _).image R.continuous_exp)
  let p (Z : Set (G × EndL)) := ∃ U ∈ 𝓝 (0 : 𝔤), ∃ B : ℝ≥0,
    ∀ z ∈ Z, ∀ x : G, (∀ X, x⁻¹ * R.exp (z.2 X) * x ∈ R.maximalCompact) →
    ∀ w : G → ℝ≥0∞, Measurable w → (∀ g : G, ∀ k ∈ R.maximalCompact, w (g * k) = w g) →
    (∫⁻ X in U, w ((R.exp X * x)⁻¹ * z.1 * (R.exp X * x)) ∂ν) ≤
      B * ∫⁻ g in T, w (x⁻¹ * g * x) ∂μ
  have hp : p (C ×ˢ S) := by
    apply (hC.prod hS).induction_on (p := p)
    · exact ⟨univ,univ_mem,0,fun _ hz => hz.elim⟩
    · rintro Z W h ⟨U,hU,B,hB⟩
      exact ⟨U,hU,B,fun z hz => hB z (h hz)⟩
    · rintro Z W ⟨U,hU,B,hB⟩ ⟨V,hV,D,hD'⟩
      refine ⟨U ∩ V,inter_mem hU hV,max B D,?_⟩
      rintro z (hz | hz) x hx' w hw hk
      · exact (lintegral_mono' (Measure.restrict_mono inter_subset_left le_rfl) le_rfl).trans
          ((hB z hz x hx' w hw hk).trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr (le_max_left _ _)) _))
      · exact (lintegral_mono' (Measure.restrict_mono inter_subset_right le_rfl) le_rfl).trans
          ((hD' z hz x hx' w hw hk).trans (mul_le_mul_left (ENNReal.coe_le_coe.mpr (le_max_right _ _)) _))
    · rintro ⟨y,P⟩ ⟨hy,hP⟩
      obtain ⟨D,hd⟩ := hD y (hc y hy)
      have hi : ∀ X, (param R D (y,P)).1 X + X + (param R D (y,P)).2 X = 0 → X = 0 := by
        intro X
        change -R.adjoint y⁻¹ X + X + P (D X) = 0 → _
        rw [add_comm _ X, ← sub_eq_add_neg]
        exact hd P hP X
      obtain ⟨N,hN,U,hU,hu,B,hb⟩ := local_change R μ ν _ hi
      refine ⟨(C ×ˢ S) ∩ (param R D ⁻¹' N), inter_mem_nhdsWithin _
        ((param_continuous R D).continuousAt.preimage_mem_nhds hN),U,hU,B,?_⟩
      rintro ⟨a,Q⟩ ⟨⟨haC,-⟩,ha⟩ x hQ w hw hk
      let W := T.indicator (fun g => w (x⁻¹ * g * x))
      have hW : Measurable W := (hw.comp (by fun_prop : Measurable (fun g => x⁻¹ * g * x))).indicator
        hT.measurableSet
      obtain ⟨hm,hb'⟩ := hb _ ha
      have H := hb' (fun g => W (a * g)) (hW.comp (measurable_const.mul measurable_id))
      rw [lintegral_mul_left_eq_self, show (∫⁻ g, W g ∂μ) = _ from lintegral_indicator hT.measurableSet (fun g => w (x⁻¹ * g * x))] at H
      refine le_trans (setLIntegral_mono' hu ?_) H
      intro X hX
      have hz : a * triple R (param R D (a,Q)) X ∈ T := Set.mul_mem_mul haC (hm hX)
      dsimp only [W]
      rw [indicator_of_mem hz, triple_eq, hk _ _ (hQ (D X))]
  obtain ⟨U,hU,B,hB⟩ := hp
  obtain ⟨V,hV,hv,hsub⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hU)
  refine ⟨T,hT,V,mem_interior_iff_mem_nhds.mp hv,hV,B,?_⟩
  intro y hy x w hw hk
  obtain ⟨P,hP,h⟩ := hx x
  exact (lintegral_mono' (Measure.restrict_mono (hsub.trans interior_subset) le_rfl) le_rfl).trans
    (hB (y,P) ⟨hy,hP⟩ x h w hw hk)

end Langlands.RealReductive.EllipticConjugation
