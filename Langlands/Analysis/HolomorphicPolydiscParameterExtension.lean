import Langlands.Analysis.SeveralComplex.ParametricHolomorphy
import Langlands.Analysis.SeveralComplex.DifferentiableAnalytic

/-! # Filling punctured polydiscs in a holomorphic family -/

noncomputable section

set_option autoImplicit false

open Function Metric Set
open scoped Real

namespace Langlands.Analysis

universe u

variable {ι : Type*} {X E : Type u} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [FiniteDimensional ℂ X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- In the filled coordinates the disk has radius `r i`. In the other
coordinates it is punctured and has radius `R i`. -/
def polydiscWithFilledCoordinates (s : Finset ι) (r R : ι → ℝ) : Set (ι → ℂ) :=
  {w | ∀ i, ‖w i‖ < (if i ∈ s then r i else R i) ∧ (i ∉ s → w i ≠ 0)}

theorem isOpen_polydiscWithFilledCoordinates (s : Finset ι) (r R : ι → ℝ) :
    IsOpen (polydiscWithFilledCoordinates s r R) := by
  have heq : polydiscWithFilledCoordinates s r R = ⋂ i : ι,
      (fun z : ι → ℂ => z i) ⁻¹' (ball 0 (if i ∈ s then r i else R i) ∩
        if i ∈ s then univ else {0}ᶜ) := by
    ext z
    simp only [polydiscWithFilledCoordinates, mem_ofPred_eq, mem_iInter, mem_preimage,
      mem_inter_iff, mem_ball, dist_zero_right]
    refine forall_congr' fun i => ?_
    by_cases hi : i ∈ s <;> simp [hi]
  rw [heq]
  refine isOpen_iInter_of_finite fun i => (isOpen_ball.inter ?_).preimage (continuous_apply i)
  split
  · exact isOpen_univ
  · exact isClosed_singleton.isOpen_compl

/-- The Cauchy integral in one coordinate over a fixed circle centered at zero. -/
def coordinateCauchyIntegral (f : X × (ι → ℂ) → E) (i : ι) (r : ℝ)
    (p : X × (ι → ℂ)) : E :=
  (2 * Real.pi * Complex.I : ℂ)⁻¹ •
    ∮ t in C(0, r), (t - p.2 i)⁻¹ • f (p.1, update p.2 i t)

omit [FiniteDimensional ℂ X] in
private theorem differentiable_updateMap (i : ι) :
    Differentiable ℂ (fun q : (X × (ι → ℂ)) × ℂ => (q.1.1, update q.1.2 i q.2)) := by
  refine (differentiable_fst.comp differentiable_fst).prodMk (differentiable_pi.mpr fun j => ?_)
  by_cases hj : j = i
  · subst j
    simpa only [update_self] using
      (differentiable_snd : Differentiable ℂ (Prod.snd : (X × (ι → ℂ)) × ℂ → ℂ))
  · simpa only [update_of_ne hj, Function.comp_def, ContinuousLinearMap.proj_apply] using
      (ContinuousLinearMap.proj j : (ι → ℂ) →L[ℂ] ℂ).differentiable.comp
        ((differentiable_snd : Differentiable ℂ (Prod.snd : X × (ι → ℂ) → (ι → ℂ))).comp
          (differentiable_fst :
            Differentiable ℂ (Prod.fst : (X × (ι → ℂ)) × ℂ → X × (ι → ℂ))))

omit [CompleteSpace E] in
theorem differentiableOn_coordinateCauchyIntegral {U W : Set (X × (ι → ℂ))} (hW : IsOpen W)
    {f : X × (ι → ℂ) → E} (hf : DifferentiableOn ℂ f U) (i : ι) {r : ℝ} (hr : 0 < r)
    (hWnorm : ∀ p ∈ W, ‖p.2 i‖ < r)
    (hmap : ∀ p ∈ W, ∀ t ∈ sphere (0 : ℂ) r, (p.1, update p.2 i t) ∈ U) :
    DifferentiableOn ℂ (coordinateCauchyIntegral f i r) W := by
  let K (p : X × (ι → ℂ)) (t : ℂ) := (t - p.2 i)⁻¹ • f (p.1, update p.2 i t)
  have hmap' : MapsTo (fun q : (X × (ι → ℂ)) × ℂ => (q.1.1, update q.1.2 i q.2))
      (W ×ˢ sphere (0 : ℂ) |r|) U := fun q hq =>
    hmap q.1 hq.1 q.2 (by simpa only [abs_of_pos hr] using hq.2)
  have hne {p : X × (ι → ℂ)} (hp : p ∈ W) {t : ℂ} (ht : t ∈ sphere (0 : ℂ) |r|) :
      t - p.2 i ≠ 0 := by
    rw [sub_ne_zero]
    intro heq
    have h := mem_sphere_zero_iff_norm.mp ht
    rw [heq, abs_of_pos hr] at h
    exact (hWnorm p hp).ne h
  have hkernel : Continuous (fun q : (X × (ι → ℂ)) × ℂ => q.2 - q.1.2 i) :=
    continuous_snd.sub ((continuous_apply i).comp (continuous_snd.comp continuous_fst))
  have hcont : ContinuousOn (uncurry K) (W ×ˢ sphere (0 : ℂ) |r|) :=
    (hkernel.continuousOn.inv₀ (fun _ hq => hne hq.1 hq.2)).smul
      (hf.continuousOn.comp (differentiable_updateMap (X := X) i).continuous.continuousOn hmap')
  have hdiff (t : ℂ) (ht : t ∈ sphere (0 : ℂ) |r|) :
      DifferentiableOn ℂ (K · t) W := by
    have hpair : Differentiable ℂ (fun p : X × (ι → ℂ) => (p, t)) :=
      differentiable_id.prodMk (differentiable_const t)
    have hup : Differentiable ℂ (fun p : X × (ι → ℂ) => (p.1, update p.2 i t)) :=
      (differentiable_updateMap (X := X) i).comp hpair
    have hcoord := (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℂ] ℂ).differentiable.comp
      (differentiable_snd : Differentiable ℂ (Prod.snd : X × (ι → ℂ) → (ι → ℂ)))
    exact ((hcoord.const_sub t).differentiableOn.inv (fun _ hp => hne hp ht)).smul
      (hf.comp hup.differentiableOn
        (fun p hp => hmap p hp t (by simpa only [abs_of_pos hr] using ht)))
  exact (SeveralComplex.differentiableOn_circleIntegral_of_continuousOn
    (G := K) (c := 0) (R := r) hW hcont hdiff).const_smul _

omit [FiniteDimensional ℂ X] in
theorem coordinateCauchyIntegral_eq {f g : X × (ι → ℂ) → E} {U : Set (X × (ι → ℂ))}
    (hg : DifferentiableOn ℂ g U) (i : ι) {r : ℝ} {p : X × (ι → ℂ)}
    (hp : ‖p.2 i‖ < r)
    (hmap : MapsTo (fun t : ℂ => (p.1, update p.2 i t)) (closedBall 0 r) U)
    (heq : ∀ t ∈ sphere (0 : ℂ) r, f (p.1, update p.2 i t) = g (p.1, update p.2 i t)) :
    coordinateCauchyIntegral f i r p = g p := by
  have hr : 0 < r := (norm_nonneg _).trans_lt hp
  have hpair : Differentiable ℂ (fun t : ℂ => (p, t)) :=
    (differentiable_const p).prodMk differentiable_id
  have hup : Differentiable ℂ (fun t : ℂ => (p.1, update p.2 i t)) :=
    (differentiable_updateMap (X := X) i).comp hpair
  have hd := hg.comp hup.differentiableOn hmap
  have hc : (∮ t in C(0, r), (t - p.2 i)⁻¹ • f (p.1, update p.2 i t)) =
      ∮ t in C(0, r), (t - p.2 i)⁻¹ • g (p.1, update p.2 i t) :=
    circleIntegral.integral_congr hr.le (fun t ht => congrArg ((t - p.2 i)⁻¹ • ·) (heq t ht))
  unfold coordinateCauchyIntegral
  rw [hc]
  simpa only [comp_apply, update_eq_self] using
    (hd.mono closure_ball_subset_closedBall).diffContOnCl
      |>.two_pi_i_inv_smul_circleIntegral_sub_inv_smul (mem_ball_zero_iff.mpr hp)

/-- Holomorphic extensions of the individual slices on an open set of parameters
give a joint extension on a smaller polydisc over the connected parameter domain. -/
theorem exists_holomorphic_polydiscParameterExtension_of_slices {V B : Set X}
    (hV : IsOpen V) (hVc : IsPreconnected V) (hB : IsOpen B)
    (hBV : B ⊆ V) (hBn : B.Nonempty)
    {r R : ι → ℝ} (hr : ∀ i, 0 < r i) (hrR : ∀ i, r i < R i)
    {f g : X × (ι → ℂ) → E}
    (hf : DifferentiableOn ℂ f (V ×ˢ polydiscWithFilledCoordinates ∅ r R))
    (hg : ∀ p ∈ B, DifferentiableOn ℂ (fun w => g (p, w)) {w | ∀ i, ‖w i‖ < R i})
    (hfg : EqOn f g (B ×ˢ polydiscWithFilledCoordinates ∅ r R)) :
    ∃ F, DifferentiableOn ℂ F (V ×ˢ {w | ∀ i, ‖w i‖ < r i}) ∧
      EqOn F f (V ×ˢ {w | ∀ i, ‖w i‖ < r i ∧ w i ≠ 0}) := by
  let P := fun s : Finset ι => polydiscWithFilledCoordinates s r R
  have houter (s : Finset ι) {w : ι → ℂ} (hw : w ∈ P s) :
      ∀ i, ‖w i‖ < R i := fun i => by
    by_cases hi : i ∈ s
    · exact (by simpa only [ite_eq_left hi] using (hw i).1 : ‖w i‖ < r i).trans (hrR i)
    · simpa only [ite_eq_right hi] using (hw i).1
  have hfill (s : Finset ι) :
      ∃ F, DifferentiableOn ℂ F (V ×ˢ P s) ∧
        EqOn F f (V ×ˢ (P s ∩ P ∅)) ∧ EqOn F g (B ×ˢ P s) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨f, hf, fun _ _ => rfl, hfg⟩
    | @insert i s hi ih =>
      obtain ⟨F, hF, hFf, hFg⟩ := ih
      let H := coordinateCauchyIntegral F i (r i)
      have hnext (w : ι → ℂ) (hw : w ∈ P (insert i s)) : ‖w i‖ < r i := by
        simpa [hi] using (hw i).1
      have hmap (w : ι → ℂ) (hw : w ∈ P (insert i s)) (t : ℂ)
          (ht : ‖t‖ < R i) (htne : t ≠ 0) : update w i t ∈ P s := by
        intro j
        by_cases hj : j = i
        · subst j
          simpa [hi, htne] using ht
        · simpa [update_of_ne hj, Finset.mem_insert, hj] using hw j
      have hH : DifferentiableOn ℂ H (V ×ˢ P (insert i s)) := by
        apply differentiableOn_coordinateCauchyIntegral
          (hV.prod (isOpen_polydiscWithFilledCoordinates _ _ _)) hF i (hr i)
        · exact fun p hp => hnext p.2 hp.2
        · intro p hp t ht
          have htn := mem_sphere_zero_iff_norm.mp ht
          exact ⟨hp.1, hmap p.2 hp.2 t (htn ▸ hrR i)
            (norm_pos_iff.mp (htn ▸ hr i))⟩
      have hHg : EqOn H g (B ×ˢ P (insert i s)) := by
        intro p hp
        have hslice : DifferentiableOn ℂ (fun q : X × (ι → ℂ) => g (p.1, q.2))
            ((univ : Set X) ×ˢ {w | ∀ j, ‖w j‖ < R j}) :=
          (hg p.1 hp.1).comp differentiable_snd.differentiableOn (fun _ hz => hz.2)
        apply coordinateCauchyIntegral_eq hslice i (hnext p.2 hp.2)
        · intro t ht
          have htn : ‖t‖ ≤ r i := by simpa only [mem_closedBall, dist_zero_right] using ht
          refine ⟨mem_univ _, fun j => ?_⟩
          by_cases hj : j = i
          · subst j
            simpa only [update_self] using htn.trans_lt (hrR i)
          · simpa only [update_of_ne hj] using houter _ hp.2 j
        · intro t ht
          have htn := mem_sphere_zero_iff_norm.mp ht
          exact hFg ⟨hp.1, hmap p.2 hp.2 t (htn ▸ hrR i)
            (norm_pos_iff.mp (htn ▸ hr i))⟩
      refine ⟨H, hH, fun p hp => ?_, hHg⟩
      have hpold : p.2 ∈ P s := by
        have hne := (hp.2.2 i).2 (Finset.notMem_empty i)
        simpa only [update_eq_self] using hmap p.2 hp.2.1 (p.2 i) (houter _ hp.2.1 i) hne
      have hfixed : EqOn (fun x => H (x, p.2)) (fun x => F (x, p.2)) V := by
        have hs : Differentiable ℂ (fun x : X => (x, p.2)) :=
          differentiable_id.prodMk (differentiable_const _)
        have ha := SeveralComplex.analyticOnNhd_of_differentiableOn hV
          (hH.comp hs.differentiableOn (fun x hx => ⟨hx, hp.2.1⟩))
        have hb := SeveralComplex.analyticOnNhd_of_differentiableOn hV
          (hF.comp hs.differentiableOn (fun x hx => ⟨hx, hpold⟩))
        obtain ⟨x, hx⟩ := hBn
        apply ha.eqOn_of_preconnected_of_eventuallyEq hb hVc (hBV hx)
        filter_upwards [hB.mem_nhds hx] with y hy
        exact (hHg (x := (y, p.2)) ⟨hy, hp.2.1⟩).trans (hFg (x := (y, p.2)) ⟨hy, hpold⟩).symm
      exact (hfixed hp.1).trans (hFf ⟨hp.1, hpold, hp.2.2⟩)
  obtain ⟨F, hF, heq, _⟩ := hfill Finset.univ
  have hfull : P Finset.univ = {w : ι → ℂ | ∀ i, ‖w i‖ < r i} := by
    ext w
    simp [P, polydiscWithFilledCoordinates]
  refine ⟨F, hfull ▸ hF, fun p hp => heq ⟨hp.1, ?_, ?_⟩⟩
  · rw [hfull]
    exact fun i => (hp.2 i).1
  · exact fun i => by simpa using ⟨(hp.2 i).1.trans (hrR i), (hp.2 i).2⟩

/-- If a holomorphic family on punctured polydiscs extends across the
coordinate hyperplanes for an open set of parameters, it extends on every
smaller polydisc for all parameters in the connected domain. -/
theorem exists_holomorphic_polydiscParameterExtension {V B : Set X}
    (hV : IsOpen V) (hVc : IsPreconnected V) (hB : IsOpen B)
    (hBV : B ⊆ V) (hBn : B.Nonempty)
    {r R : ι → ℝ} (hr : ∀ i, 0 < r i) (hrR : ∀ i, r i < R i)
    {f g : X × (ι → ℂ) → E}
    (hf : DifferentiableOn ℂ f (V ×ˢ polydiscWithFilledCoordinates ∅ r R))
    (hg : DifferentiableOn ℂ g (B ×ˢ {w | ∀ i, ‖w i‖ < R i}))
    (hfg : EqOn f g (B ×ˢ polydiscWithFilledCoordinates ∅ r R)) :
    ∃ F, DifferentiableOn ℂ F (V ×ˢ {w | ∀ i, ‖w i‖ < r i}) ∧
      EqOn F f (V ×ˢ {w | ∀ i, ‖w i‖ < r i ∧ w i ≠ 0}) :=
  exists_holomorphic_polydiscParameterExtension_of_slices hV hVc hB hBV hBn hr hrR hf
    (fun p hp => hg.comp ((differentiable_const p).prodMk differentiable_id).differentiableOn
      (fun _ hz => ⟨hp, hz⟩)) hfg

end Langlands.Analysis
