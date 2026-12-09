import Langlands.Analysis.ConstantCoefficientLineODE
import Mathlib.Analysis.Analytic.Uniqueness

/-! # Exponential-polynomial expansion for coordinate ordinary differential equations -/

noncomputable section

open Filter Polynomial Set
open scoped ContDiff Topology

set_option autoImplicit false

namespace Langlands.Analysis

open PolyExpLimit (mono mono_linearIndependent exists_finset_separating)

private theorem analyticAt_mono (r : ℕ → ℂ) (j : ℕ) (x : ℝ) :
    AnalyticAt ℝ (mono r j) x := by
  have hcast : AnalyticAt ℝ (fun t : ℝ => (t : ℂ)) x := Complex.ofRealCLM.analyticAt x
  have hlin : AnalyticAt ℝ (fun t : ℝ => r j * (t : ℂ)) x :=
    (analyticAt_const (v := r j)).mul hcast
  have hexp : AnalyticAt ℝ Complex.exp (r j * (x : ℂ)) :=
    analyticAt_cexp.restrictScalars
  exact (hcast.pow _).mul (hexp.comp (f := fun t : ℝ => r j * (t : ℂ)) hlin)

private theorem sampleCoefficients (N : ℕ) (r : ℕ → ℂ) {J : Set ℝ}
    (hJ : IsOpen J) (hne : J.Nonempty) :
    ∃ (S : Finset J) (L : (S → ℂ) →ₗ[ℂ] (Fin N → ℂ)),
      ∀ b : Fin N → ℂ, L (fun s => ∑ j : Fin N, b j * mono r j (s : J)) = b := by
  classical
  let ev (t : J) : Module.Dual ℂ (Fin N → ℂ) :=
    ∑ j : Fin N, (mono r j t) • LinearMap.proj j
  have hev (t : J) (b : Fin N → ℂ) : ev t b = ∑ j : Fin N, b j * mono r j t := by
    simp [ev, mul_comm]
  have hsep : ∀ b, (∀ t, ev t b = 0) → b = 0 := by
    intro b hb
    let g (t : ℝ) := ∑ j : Fin N, b j * mono r j t
    have hg : AnalyticOnNhd ℝ g univ := fun t _ => Finset.univ.analyticAt_fun_sum
      fun j _ => analyticAt_const.mul (analyticAt_mono r j t)
    obtain ⟨t, ht⟩ := hne
    have hzero : g =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [hJ.mem_nhds ht] with u hu
      exact (hev ⟨u, hu⟩ b).symm.trans (hb ⟨u, hu⟩)
    have heq := hg.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
      isPreconnected_univ (mem_univ t) hzero
    have hsum : ∑ j : Fin N, b j • mono r j = (0 : ℝ → ℂ) := by
      funext u
      simpa only [g, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using
        heq (mem_univ u)
    funext j
    exact (Fintype.linearIndependent_iff.mp (mono_linearIndependent N r) b hsum) j
  obtain ⟨S, hS⟩ := exists_finset_separating ev hsep
  let M : (Fin N → ℂ) →ₗ[ℂ] (S → ℂ) := LinearMap.pi fun s => ev s.val
  have hM : Function.Injective M := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    exact fun b hb => hS b fun t ht => congrFun hb ⟨t, ht⟩
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective M (LinearMap.ker_eq_bot.mpr hM)
  refine ⟨S, L, fun b => ?_⟩
  have hMb : (fun s : S => ∑ j : Fin N, b j * mono r j (s : J)) = M b :=
    funext fun s => (hev s.val b).symm
  rw [hMb]
  exact LinearMap.congr_fun hL b

private theorem expansionOnBox (m : ℕ) (N : Fin m → ℕ) (r : Fin m → ℕ → ℂ)
    (J : Fin m → Set ℝ) (hJ : ∀ i, IsOpen (J i)) (hne : ∀ i, (J i).Nonempty)
    (f : (Fin m → ℝ) → ℂ)
    (hslice : ∀ x ∈ univ.pi J, ∀ i, ∃ b : Fin (N i) → ℂ,
      ∀ t ∈ J i, f (Function.update x i t) = ∑ j, b j * mono (r i) j t) :
    ∃ b : (∀ i, Fin (N i)) → ℂ,
      EqOn f (fun x => ∑ v, b v * ∏ i, mono (r i) (v i) (x i)) (univ.pi J) := by
  classical
  induction m with
  | zero =>
    refine ⟨fun _ => f (fun i => Fin.elim0 i), fun x _ => ?_⟩
    have hx : x = fun i => Fin.elim0 i := Subsingleton.elim _ _
    rw [hx]
    simp
  | succ m ih =>
    obtain ⟨S, L, hL⟩ := sampleCoefficients (N 0) (r 0) (hJ 0) (hne 0)
    have htail (s : S) : ∃ b : (∀ i : Fin m, Fin (N i.succ)) → ℂ,
        EqOn (fun x => f (Fin.cons (s : J 0).val x))
          (fun x => ∑ v, b v * ∏ i : Fin m, mono (r i.succ) (v i) (x i))
          (univ.pi (fun i : Fin m => J i.succ)) := by
      refine ih (fun i => N i.succ) (fun i => r i.succ) (fun i => J i.succ)
        (fun i => hJ i.succ) (fun i => hne i.succ) _ (fun x hx i => ?_)
      have hcons : Fin.cons (s : J 0).val x ∈ univ.pi J := by
        intro k _
        cases k using Fin.cases with
        | zero => simpa only [Fin.cons_zero] using (s : J 0).property
        | succ k => simpa only [Fin.cons_succ] using hx k (mem_univ k)
      obtain ⟨b, hb⟩ := hslice _ hcons i.succ
      exact ⟨b, fun t ht => by rw [Fin.cons_update]; exact hb t ht⟩
    choose B hB using htail
    let A (s : S) (j : Fin (N 0)) := L (fun k : S => if s = k then 1 else 0) j
    let c (v : ∀ i, Fin (N i)) := ∑ s : S, A s (v 0) * B s (Fin.tail v)
    refine ⟨c, fun x hx => ?_⟩
    have hxtail : Fin.tail x ∈ univ.pi (fun i : Fin m => J i.succ) :=
      fun i _ => hx i.succ (mem_univ _)
    obtain ⟨b, hb⟩ := hslice x hx 0
    have hupdate (t : ℝ) : Function.update x 0 t = Fin.cons t (Fin.tail x) := by
      funext i
      cases i using Fin.cases <;> simp [Fin.tail]
    have hsample : L (fun s : S => f (Fin.cons (s : J 0).val (Fin.tail x))) = b := by
      convert hL b using 2
      funext s
      rw [← hupdate]
      exact hb _ (s : J 0).property
    have hcoef (j : Fin (N 0)) :
        b j = ∑ s : S, f (Fin.cons (s : J 0).val (Fin.tail x)) * A s j := by
      rw [← hsample, LinearMap.pi_apply_eq_sum_univ]
      simp only [A, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc
      f x = ∑ j : Fin (N 0), b j * mono (r 0) j (x 0) := by
        simpa using hb _ (hx 0 (mem_univ 0))
      _ = ∑ j : Fin (N 0), ∑ v : (∀ i : Fin m, Fin (N i.succ)),
          (∑ s : S, A s j * B s v) *
            (mono (r 0) j (x 0) * ∏ i : Fin m, mono (r i.succ) (v i) (x i.succ)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        simp_rw [hcoef, Finset.sum_mul]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        have hs := hB s hxtail
        dsimp only at hs
        rw [hs]
        simp only [Finset.sum_mul, Fin.tail]
        exact Finset.sum_congr rfl fun v _ => by ring
      _ = ∑ v, c v * ∏ i, mono (r i) (v i) (x i) := by
        let u (w : Fin (N 0) × (∀ i : Fin m, Fin (N i.succ))) :=
          (∑ s : S, A s w.1 * B s w.2) *
            (mono (r 0) w.1 (x 0) * ∏ i : Fin m, mono (r i.succ) (w.2 i) (x i.succ))
        trans ∑ w, u w
        · exact (Fintype.sum_prod_type u).symm
        · exact Fintype.sum_equiv (Fin.consEquiv (fun i => Fin (N i))) u _ (fun v => by
            simp [u, c, Fin.prod_univ_succ, Fin.consEquiv])

private theorem analyticAt_expansion {m : ℕ} (N : Fin m → ℕ) (r : Fin m → ℕ → ℂ)
    (b : (∀ i, Fin (N i)) → ℂ) (x : Fin m → ℝ) :
    AnalyticAt ℝ (fun y : Fin m → ℝ => ∑ v, b v * ∏ i, mono (r i) (v i) (y i)) x := by
  classical
  apply Finset.univ.analyticAt_fun_sum
  intro v _
  apply analyticAt_const.mul
  apply Finset.univ.analyticAt_fun_prod
  intro i _
  let e : (Fin m → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  change AnalyticAt ℝ (mono (r i) (v i) ∘ e) x
  exact (analyticAt_mono (r i) (v i) (e x)).comp (e.analyticAt x)

/-- Monic constant-coefficient equations in the coordinate directions give a single sum
of products of monomial exponentials on an open connected domain. -/
def CoordinateODEExpansionStatement : Prop :=
  ∀ (m : ℕ) (p : Fin m → Polynomial ℂ), (∀ i, (p i).Monic) →
    ∃ r : Fin m → ℕ → ℂ,
      (∀ i, p i = ∏ j ∈ Finset.range (p i).natDegree, (X - C (r i j))) ∧
      ∀ (U : Set (Fin m → ℝ)), IsOpen U → IsPreconnected U →
      ∀ (f : (Fin m → ℝ) → ℂ),
        (∀ (x : Fin m → ℝ) (i : Fin m) (t : ℝ), Function.update x i t ∈ U →
          let g (s : ℝ) := f (Function.update x i s)
          ContDiffAt ℝ ∞ g t ∧
            ∑ j ∈ Finset.range ((p i).natDegree + 1), (p i).coeff j * iteratedDeriv j g t = 0) →
        ∃ b : (∀ i, Fin (p i).natDegree) → ℂ,
          EqOn f (fun x => ∑ v, b v * ∏ i, mono (r i) (v i) (x i)) U

theorem coordinateODEExpansion : CoordinateODEExpansionStatement := by
  classical
  intro m p hp
  choose r hr hsolve using fun i => constantCoefficientLineODE (p i) (hp i)
  refine ⟨r, hr, fun U hU hconn f hf => ?_⟩
  let N (i : Fin m) := (p i).natDegree
  have hlocal (x : Fin m → ℝ) (hx : x ∈ U) :
      ∃ b : (∀ i, Fin (N i)) → ℂ,
        f =ᶠ[𝓝 x] fun y => ∑ v, b v * ∏ i, mono (r i) (v i) (y i) := by
    obtain ⟨J, hJ, hsub⟩ := isOpen_pi_iff'.mp hU x hx
    choose ε hε hball using fun i => Metric.mem_nhds_iff.mp ((hJ i).1.mem_nhds (hJ i).2)
    let A (i : Fin m) := Metric.ball (x i) (ε i)
    have hA : univ.pi A ⊆ U := (pi_mono fun i _ => hball i).trans hsub
    have hslice (y) (hy : y ∈ univ.pi A) (i : Fin m) :=
      show ∃ b : Fin (N i) → ℂ,
        ∀ t ∈ A i, f (Function.update y i t) = ∑ j, b j * mono (r i) j t from by
      have hmem (t : ℝ) (ht : t ∈ A i) : Function.update y i t ∈ U := by
        apply hA
        intro k _
        by_cases hk : k = i
        · simpa [hk] using ht
        · simpa only [Function.update_of_ne hk] using hy k (mem_univ k)
      exact hsolve i (A i) Metric.isOpen_ball (convex_ball _ _).isPreconnected _
        (fun t ht => (hf y i t (hmem t ht)).1) (fun t ht => (hf y i t (hmem t ht)).2)
    obtain ⟨b, hb⟩ := expansionOnBox m N r A (fun _ => Metric.isOpen_ball)
      (fun i => ⟨x i, Metric.mem_ball_self (hε i)⟩) f hslice
    refine ⟨b, ?_⟩
    have hAx : univ.pi A ∈ 𝓝 x :=
      (isOpen_set_pi finite_univ (fun _ _ => Metric.isOpen_ball)).mem_nhds
        (fun i _ => Metric.mem_ball_self (hε i))
    filter_upwards [hAx] with y hy
    exact hb hy
  by_cases hne : U.Nonempty
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨b, hb⟩ := hlocal x hx
    have han : AnalyticOnNhd ℝ f U := by
      intro y hy
      obtain ⟨c, hc⟩ := hlocal y hy
      exact (analyticAt_congr hc).mpr (analyticAt_expansion N r c y)
    exact ⟨b, han.eqOn_of_preconnected_of_eventuallyEq
      (fun y _ => analyticAt_expansion N r b y) hconn hx hb⟩
  · exact ⟨0, fun x hx => (hne ⟨x, hx⟩).elim⟩

end Langlands.Analysis
