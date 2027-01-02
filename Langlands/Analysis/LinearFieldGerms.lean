import Langlands.Analysis.DistributionSupportPowerProof
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-! # Multipliers of germs of eigendistributions -/

noncomputable section

namespace Langlands.Analysis.LinearField

open Set Filter TopologicalSpace Metric Distribution Module
open scoped ContDiff Distributions Topology

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
  {ι : Type v} {L : ι → End ℝ E} {z : ι → ℂ} {x : E}
  {T S : 𝓓(Ω, ℂ) →L[ℂ] ℂ}

/-- A distributional germ vanishes at `x` after multiplication by `q`. -/
def Kills (x : E) (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ) (q : E → ℂ) (hq : ContDiff ℝ ∞ q) : Prop :=
  ∀ᶠ U in (𝓝 x).smallSets, ∀ a : 𝓓(Ω, ℂ), tsupport a ⊆ U → T (multiplyTest q hq a) = 0

/-- Multiplication by a real symbol on tests. -/
def act (p : E → ℝ) (hp : ContDiff ℝ ∞ p) (a : 𝓓(Ω, ℂ)) : 𝓓(Ω, ℂ) :=
  multiplyTest (fun y => p y) (Complex.ofRealCLM.contDiff.comp hp) a

@[simp] theorem act_apply (p : E → ℝ) (hp : ContDiff ℝ ∞ p) (a : 𝓓(Ω, ℂ)) (y : E) :
    act p hp a y = (p y : ℂ) * a y := rfl

theorem act_sub (p : E → ℝ) (hp : ContDiff ℝ ∞ p) (a : 𝓓(Ω, ℂ)) :
    tsupport (act p hp a) ⊆ tsupport a := tsupport_mul_subset_right

/-- Transposed multiplication by a real symbol. -/
def times (p : E → ℝ) (hp : ContDiff ℝ ∞ p) (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ) :
    𝓓(Ω, ℂ) →L[ℂ] ℂ :=
  T.comp (multiplyTestCLM (fun y => p y) (Complex.ofRealCLM.contDiff.comp hp))

theorem times_apply (p : E → ℝ) (hp : ContDiff ℝ ∞ p) (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ)
    (a : 𝓓(Ω, ℂ)) : times p hp T a = T (act p hp a) := by
  exact congrArg T (multiplyTestCLM_eq (Complex.ofRealCLM ∘ p) (Complex.ofRealCLM.contDiff.comp hp) a)

/-- The real form of the annihilator. -/
def Annihilates (x : E) (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ) (p : E → ℝ) (hp : ContDiff ℝ ∞ p) : Prop :=
  ∀ᶠ U in (𝓝 x).smallSets, ∀ a : 𝓓(Ω, ℂ), tsupport a ⊆ U → T (act p hp a) = 0

variable {p q : E → ℝ} {hp : ContDiff ℝ ∞ p} {hq : ContDiff ℝ ∞ q}

theorem annihilates_iff : Annihilates x T p hp ↔ x ∉ dsupport (times p hp T) := by
  simp only [Annihilates, notMem_dsupport_iff_eventually, IsVanishingOn, times_apply]

theorem Annihilates.times (h : Annihilates x T p hp) (q : E → ℝ) (hq : ContDiff ℝ ∞ q) :
    Annihilates x (times q hq T) p hp := by
  unfold Annihilates at *
  filter_upwards [h] with U hU a ha
  rw [times_apply, show act q hq (act p hp a) = act p hp (act q hq a) by
    ext y; simp [mul_left_comm]]
  exact hU _ ((act_sub _ _ _).trans ha)

variable [FiniteDimensional ℝ E]

theorem Kills.zero {b : E → ℂ} {hb : ContDiff ℝ ∞ b}
    (h : Kills x T b hb) (hx : x ∈ dsupport T) : b x = 0 := by
  obtain ⟨U, hU, hu⟩ := eventually_smallSets.mp h
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.mp hU
  let w : ContDiffBump x := ⟨r / 2, r, by positivity, by linarith⟩
  let S := times w w.contDiff T
  have hm (a : 𝓓(Ω, ℂ)) : S (multiplyTest b hb a) = 0 := by
    unfold S
    rw [times_apply, show act w w.contDiff (multiplyTest b hb a) =
        multiplyTest b hb (act w w.contDiff a) by
      apply TestFunction.ext; intro y
      exact mul_left_comm _ _ _]
    apply hu U (Subset.refl U)
    refine tsupport_mul_subset_left.trans ?_
    refine (tsupport_comp_subset Complex.ofRealCLM.map_zero w).trans ?_
    rw [w.tsupport_eq]; exact hrU
  have hs : x ∈ dsupport S := by
    apply (mem_dsupport_iff_forall_exists_ne x).mpr
    intro V hv ho
    obtain ⟨a, ha, hne⟩ := (mem_dsupport_iff_forall_exists_ne x).mp hx
      (V ∩ ball x w.rIn) ⟨hv, mem_ball_self w.rIn_pos⟩ (ho.inter isOpen_ball)
    refine ⟨a, ha.trans inter_subset_left, ?_⟩
    unfold S
    rw [times_apply, show act w w.contDiff a = a by
      apply TestFunction.ext; intro y
      by_cases hy : y ∈ tsupport a
      · simp [w.one_of_mem_closedBall (ball_subset_closedBall (ha hy).2)]
      · simp [image_eq_zero_of_notMem_tsupport hy]]
    exact hne
  exact (distributionSymbolSupport S (fun _ : Unit => b) (fun _ => hb) (fun _ => hm)).1 hs ()

theorem Annihilates.zero (h : Annihilates x T p hp) (hx : x ∈ dsupport T) : p x = 0 :=
  Complex.ofReal_eq_zero.mp (Kills.zero (b := fun y => p y)
    (hb := Complex.ofRealCLM.contDiff.comp hp) h hx)

/-- Differentiation along a linear field. -/
def D {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (A : End ℝ E) (f : E → F)
    (y : E) := fderiv ℝ f y (A y)

theorem smooth_D {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (A : End ℝ E)
    {f : E → F} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (D A f) :=
  (hf.fderiv_right (by simp)).clm_apply (LinearMap.toContinuousLinearMap A).contDiff

omit [FiniteDimensional ℝ E] in
theorem D_sub (A : End ℝ E) (a : 𝓓(Ω, ℂ)) : tsupport (D A a) ⊆ tsupport a := by
  refine (closure_mono ?_).trans (tsupport_fderiv_subset ℝ)
  intro y hy he
  exact hy (by unfold D; rw [he]; rfl)

/-- The derivative test, with support inside the original support. -/
def diffTest (A : End ℝ E) (a : 𝓓(Ω, ℂ)) : 𝓓(Ω, ℂ) :=
  ⟨D A a, smooth_D A a.contDiff,
    a.hasCompactSupport.of_isClosed_subset isClosed_closure (D_sub A a),
    (D_sub A a).trans a.tsupport_subset⟩

theorem diffTest_act (A : End ℝ E) (p : E → ℝ) (hp : ContDiff ℝ ∞ p) (a : 𝓓(Ω, ℂ)) :
    diffTest A (act p hp a) = act (D A p) (smooth_D A hp) a + act p hp (diffTest A a) := by
  apply TestFunction.ext; intro y
  change fderiv ℝ ((Complex.ofRealCLM ∘ p) * ⇑a) y (A y) =
    (↑(fderiv ℝ p y (A y)) : ℂ) * a y + p y * fderiv ℝ a y (A y)
  have h := (hp.differentiable (by simp) y).hasFDerivAt
  have h' := (Complex.ofRealCLM.hasFDerivAt.comp y h).mul
    (a.contDiff.differentiable (by simp) y).hasFDerivAt
  rw [h'.fderiv]
  simp [mul_comm, add_comm]

/-- Joint eigen-equations on the germ. -/
def Eigen (L : ι → End ℝ E) (z : ι → ℂ) (x : E) (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ) : Prop :=
  ∀ i, ∀ᶠ U in (𝓝 x).smallSets, ∀ a : 𝓓(Ω, ℂ), tsupport a ⊆ U →
    T (diffTest (L i) a) = z i * T a

theorem Eigen.comm (h : Eigen L z x T) (p : E → ℝ) (hp : ContDiff ℝ ∞ p) (i : ι) :
    ∀ᶠ U in (𝓝 x).smallSets, ∀ a : 𝓓(Ω, ℂ), tsupport a ⊆ U →
      T (act (D (L i) p) (smooth_D _ hp) a) + T (act p hp (diffTest (L i) a)) =
        z i * T (act p hp a) := by
  filter_upwards [h i] with U hU a ha
  rw [← map_add, ← diffTest_act]
  exact hU _ ((act_sub _ _ _).trans ha)

theorem Eigen.deriv (h : Eigen L z x T) (ha : Annihilates x T p hp) (i : ι) :
    Annihilates x T (D (L i) p) (smooth_D _ hp) := by
  unfold Annihilates at *
  filter_upwards [h.comm p hp i, ha] with U hU hu a hs
  have e := hU a hs
  rw [hu _ ((D_sub _ _).trans hs), hu a hs, add_zero, mul_zero] at e
  exact e

theorem Eigen.times (h : Eigen L z x T)
    (ha : ∀ i, Annihilates x T (D (L i) p) (smooth_D _ hp)) :
    Eigen L z x (times p hp T) := by
  intro i
  filter_upwards [h.comm p hp i, ha i] with U hU hu a hs
  have e := hU a hs
  rw [hu a hs, zero_add] at e
  rw [times_apply, times_apply]; exact e

omit [FiniteDimensional ℝ E] in
theorem lastPower (hx : x ∈ dsupport T) (p : E → ℝ) (hp : ContDiff ℝ ∞ p)
    (h : ∃ m : ℕ, Annihilates x T (p ^ m) (hp.pow m)) :
    ∃ n : ℕ, x ∈ dsupport (times (p ^ n) (hp.pow n) T) ∧
      Annihilates x T (p ^ (n+1)) (hp.pow (n+1)) := by
  classical
  have pos : Nat.find h ≠ 0 := by
    intro he
    have h0 := Nat.find_spec h
    rw [he, annihilates_iff] at h0
    apply h0
    suffices times (p ^ 0) (hp.pow 0) T = T by rwa [this]
    ext a
    rw [times_apply, show act (p ^ 0) (hp.pow 0) a = a by ext; simp]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero pos
  refine ⟨n, ?_, by have hs := Nat.find_spec h; rw [hn] at hs; exact hs⟩
  exact of_not_not (fun he => Nat.find_min h (show n < Nat.find h by omega)
    (annihilates_iff.mpr he))

omit [FiniteDimensional ℝ E] in
theorem deriv_power (A : End ℝ E) (p : E → ℝ) (hp : ContDiff ℝ ∞ p) (n : ℕ) (y : E) :
    D A (p ^ (n+1)) y = ((n : ℝ) + 1) * p y ^ n * D A p y := by
  simp [D, fderiv_pow _ (hp.differentiable (by simp) y), nsmul_eq_mul]

private theorem power_annihilates (hx : x ∈ Ω) (hxT : x ∈ dsupport T)
    (hp : ContDiff ℝ ∞ p) (hz : ∀ y ∈ Ω, y ∈ dsupport T → p y = 0) :
    ∃ m : ℕ, Annihilates x T (p ^ m) (hp.pow m) := by
  obtain ⟨m, _, hm⟩ := distributionSupportPower T p hp hz x hx hxT
  have hpow : Annihilates x T (p ^ m) (hp.pow m) := by
    rw [notMem_dsupport_iff_eventually] at hm
    filter_upwards [hm] with U hU a ha
    convert hU a ha using 2
    apply TestFunction.ext; intro y
    change ↑((p ^ m) y) * a y = (p y : ℂ) ^ m * a y
    simp
  exact ⟨m, hpow⟩

/-- Every field derivative of an equation for the support still vanishes on it. -/
theorem tangent (h : Eigen L z x T) (hx : x ∈ Ω) (hxT : x ∈ dsupport T)
    (hp : ContDiff ℝ ∞ p) (hz : ∀ y ∈ Ω, y ∈ dsupport T → p y = 0) (i : ι) :
    D (L i) p x = 0 := by
  obtain ⟨m, hpow⟩ := power_annihilates hx hxT hp hz
  obtain ⟨n, hn, hann⟩ := lastPower hxT p hp ⟨m, hpow⟩
  refine Annihilates.zero (hp := smooth_D _ hp) ?_ hn
  filter_upwards [h.deriv hann i] with U hU a ha
  have e := hU a ha
  let b := act (D (L i) p) (smooth_D _ hp) a
  have eq : act (D (L i) (p ^ (n+1))) (smooth_D _ (hp.pow _)) a =
      ((n : ℂ) + 1) • act (p ^ n) (hp.pow n) b := by
    apply TestFunction.ext; intro y
    change _ = ((n : ℂ) + 1) * act (p ^ n) (hp.pow n) b y
    simp [b, deriv_power _ _ hp, mul_assoc]
  rw [eq, map_smul, smul_eq_mul] at e
  rw [times_apply]
  exact (mul_eq_zero.mp e).resolve_left (by exact_mod_cast Nat.succ_ne_zero n)

/-- Induction on iterated derivatives, with the zero function as base case.
For a finite family this expresses a finite bound on nonzero derivative lengths. -/
inductive Bounded (L : ι → End ℝ E) : (E → ℝ) → Prop
  | zero : Bounded L 0
  | step {p : E → ℝ} (smooth : ContDiff ℝ ∞ p) (deriv : ∀ i, Bounded L (D (L i) p)) : Bounded L p

omit [FiniteDimensional ℝ E] in
theorem Bounded.smooth (h : Bounded L p) : ContDiff ℝ ∞ p := by
  cases h with
  | zero => exact contDiff_const
  | step hp _ => exact hp

/-- A nonzero joint eigengerm whose annihilator contains the one for `T`. -/
structure Refines (L : ι → End ℝ E) (z : ι → ℂ) (x : E)
    (T S : 𝓓(Ω, ℂ) →L[ℂ] ℂ) : Prop where
  eigen : Eigen L z x S
  ne : x ∈ dsupport S
  keep : ∀ (p : E → ℝ) (hp : ContDiff ℝ ∞ p), Annihilates x T p hp → Annihilates x S p hp

theorem Refines.trans {R : 𝓓(Ω, ℂ) →L[ℂ] ℂ} (hs : Refines L z x T S) (hr : Refines L z x S R) :
    Refines L z x T R :=
  ⟨hr.eigen, hr.ne, fun p hp h => hr.keep p hp (hs.keep p hp h)⟩

/-- Annihilation of the first derivatives lets us retain the eigen-equations
when we multiply by the last surviving power. -/
theorem Refines.refinePower (hs : Refines L z x T S) (hx : x ∈ Ω) (hxT : x ∈ dsupport T)
    (hp : ContDiff ℝ ∞ p) (hz : ∀ y ∈ Ω, y ∈ dsupport T → p y = 0)
    (hd : ∀ i, Annihilates x S (D (L i) p) (smooth_D _ hp)) :
    ∃ R, Refines L z x S R ∧ Annihilates x R p hp := by
  obtain ⟨m, hpow⟩ := power_annihilates hx hxT hp hz
  obtain ⟨n, hn, hann⟩ := lastPower hs.ne p hp ⟨m, hs.keep _ _ hpow⟩
  refine ⟨times (p ^ n) (hp.pow n) S,
    ⟨hs.eigen.times ?_, hn, fun _ _ h => h.times _ _⟩, ?_⟩
  · intro i
    filter_upwards [hd i] with U hU a ha
    cases n with
    | zero =>
      have e : act (D (L i) (p ^ 0)) (smooth_D _ (hp.pow 0)) a = 0 := by
        apply TestFunction.ext; intro y
        simp [D, Pi.one_def]
      rw [e, map_zero]
    | succ k =>
      have e : act (D (L i) (p ^ (k+1))) (smooth_D _ (hp.pow _)) a =
          ((k : ℂ) + 1) • act (D (L i) p) (smooth_D _ hp) (act (p ^ k) (hp.pow k) a) := by
        apply TestFunction.ext; intro y
        change _ = ((k : ℂ) + 1) * act (D (L i) p) _ _ y
        simp [deriv_power _ _ hp]; ring
      rw [e, map_smul, hU _ ((act_sub _ _ _).trans ha), smul_zero]
  · filter_upwards [hann] with U hU a ha
    rw [times_apply, show act (p ^ n) (hp.pow n) (act p hp a) =
      act (p ^ (n+1)) (hp.pow _) a by ext; simp [pow_succ, mul_assoc]]
    exact hU a ha

/-- A finite collection of refinements can be imposed successively. -/
theorem refineFamily {κ : Type*} [Fintype κ] {f : κ → E → ℝ} (hf : ∀ k, ContDiff ℝ ∞ (f k))
    (hs : Refines L z x T S) (step : ∀ k, ∀ S', Refines L z x T S' →
      ∃ R, Refines L z x S' R ∧ Annihilates x R (f k) (hf k)) :
    ∃ R, Refines L z x S R ∧ ∀ k, Annihilates x R (f k) (hf k) := by
  classical
  suffices ∀ s : Finset κ, ∃ R, Refines L z x S R ∧ ∀ k ∈ s, Annihilates x R (f k) (hf k) by
    simpa using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨S, ⟨hs.eigen, hs.ne, fun _ _ h => h⟩, by simp⟩
  | @insert k s _ ih =>
    obtain ⟨R, hr, hR⟩ := ih
    obtain ⟨R', hr', hR'⟩ := step k R (hs.trans hr)
    refine ⟨R', hr.trans hr', ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hR'
    exact hr'.keep _ _ (hR j hj)

/-- Clear an equation of the support while keeping a nonzero eigenvector germ. -/
theorem clear [Fintype ι] (hT : ∀ y, Eigen L z y T) (hx : x ∈ Ω) (hxT : x ∈ dsupport T)
    (hb : Bounded L p) (hz : ∀ y ∈ Ω, y ∈ dsupport T → p y = 0)
    (S : 𝓓(Ω, ℂ) →L[ℂ] ℂ) (hs : Refines L z x T S) :
    ∃ R, Refines L z x S R ∧ Annihilates x R p hb.smooth := by
  induction hb generalizing S with
  | zero =>
    refine ⟨S, ⟨hs.eigen, hs.ne, fun _ _ h => h⟩, Eventually.of_forall ?_⟩
    intro U a _
    rw [show act 0 _ a = 0 by ext; simp, map_zero]
  | @step p hp hd ih =>
    obtain ⟨R, hr, hR⟩ := refineFamily (fun i => smooth_D (L i) hp) hs
      (fun i => ih i (fun y hy h => tangent (hT y) hy h hp hz i))
    obtain ⟨R', hr', hR'⟩ := (hs.trans hr).refinePower hx hxT hp hz hR
    exact ⟨R', hr.trans hr', hR'⟩

end Langlands.Analysis.LinearField
