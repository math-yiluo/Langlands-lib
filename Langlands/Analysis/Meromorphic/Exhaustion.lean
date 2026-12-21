import Langlands.Analysis.Meromorphic.ScalarIdentity
import Langlands.Analysis.SeveralComplex.EntireIdentity
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # Meromorphic families from an exhaustion by regularized formulas -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Analysis.Meromorphic

open Set Filter Metric
open scoped Manifold Topology

universe u v w

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {V : E → Type v} [∀ s, AddCommMonoid (V s)] [∀ s, Module ℂ (V s)]
  {D : ℕ → Set E}

/-- A sequence of regularized formulas on increasing connected open sets.
Only agreement with the initial formula on the first open set is required.
The vector spaces can vary with the parameter, and holomorphy is imposed separately
on scalar observations. -/
structure MeromorphicExhaustion (V : E → Type v) [∀ s, AddCommMonoid (V s)]
    [∀ s, Module ℂ (V s)] (D : ℕ → Set E) where
  isOpen : ∀ n, IsOpen (D n)
  isConnected : ∀ n, IsConnected (D n)
  increasing : Monotone D
  cover : ∀ s, ∃ n, s ∈ D n
  den : ℕ → E → ℂ
  num : ℕ → ∀ s, V s
  entire : ∀ n, Differentiable ℂ (den n)
  nonzero : ∀ n, den n ≠ 0
  initial : ∀ s, den 0 s = 1
  agree : ∀ n s, s ∈ D 0 → den n s • num 0 s = num n s

namespace MeromorphicExhaustion

variable (a : MeromorphicExhaustion V D)

/-- The common open set where some regularized formula can be divided. -/
def domain : Set E := {s | ∃ n, s ∈ D n ∧ a.den n s ≠ 0}

theorem isOpen_domain : IsOpen a.domain := by
  have h : a.domain = ⋃ n, D n ∩ {s | a.den n s ≠ 0} := by
    ext s
    simp [domain]
  rw [h]
  exact isOpen_iUnion fun n => (a.isOpen n).inter
    (isOpen_ne_fun (a.entire n).continuous continuous_const)

theorem initial_subset : D 0 ⊆ a.domain := fun s hs =>
  ⟨0, hs, by rw [a.initial]; exact one_ne_zero⟩

/-- Choose a single value for all linear observations, using zero off the domain. -/
def value (s : E) : V s := by
  classical
  exact if hs : s ∈ a.domain then
    (a.den hs.choose s)⁻¹ • a.num hs.choose s else 0

theorem value_of_mem {s : E} (hs : s ∈ a.domain) :
    a.value s = (a.den hs.choose s)⁻¹ • a.num hs.choose s := by
  classical
  rw [value, dite_eq_left hs]

theorem value_initial {s : E} (hs : s ∈ D 0) : a.value s = a.num 0 s := by
  have h := a.initial_subset hs
  rw [a.value_of_mem h, ← a.agree _ s hs, inv_smul_smul₀ h.choose_spec.2]

theorem value_zero {s : E} (hs : s ∉ a.domain) : a.value s = 0 := by
  classical
  rw [value, dite_eq_right hs]

variable (T : ∀ s, V s →ₗ[ℂ] ℂ)

/-- Holomorphy of an observation after clearing each denominator. -/
def Regular (a : MeromorphicExhaustion V D) (T : ∀ s, V s →ₗ[ℂ] ℂ) : Prop :=
  ∀ n, DifferentiableOn ℂ (fun s => T s (a.num n s)) (D n)

variable {a T}

theorem Regular.cross (h : a.Regular T) {i j : ℕ} {z : E} (hi : z ∈ D i) (hj : z ∈ D j) :
    a.den i z * T z (a.num j z) = a.den j z * T z (a.num i z) := by
  let n := min i j
  have hni : D n ⊆ D i := a.increasing (min_le_left i j)
  have hnj : D n ⊆ D j := a.increasing (min_le_right i j)
  have hz : z ∈ D n := by
    rcases le_total i j with hij | hji
    · simpa [n, min_eq_left hij] using hi
    · simpa [n, min_eq_right hji] using hj
  have hd := ((a.entire i).differentiableOn.mul ((h j).mono hnj)).sub
    ((a.entire j).differentiableOn.mul ((h i).mono hni))
  have he := differentiableOn_eqOn_zero_of_isPreconnected hd (a.isOpen n)
    (a.isConnected n).isPreconnected (a.isOpen 0) (a.increasing (Nat.zero_le n))
    (a.isConnected 0).nonempty
  refine sub_eq_zero.mp (he ?_ hz)
  intro s hs
  change a.den i s * T s (a.num j s) - a.den j s * T s (a.num i s) = 0
  rw [← a.agree i s hs, ← a.agree j s hs, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
    mul_left_comm, sub_self]

theorem Regular.clear (h : a.Regular T) (i : ℕ) {s : E} (hs : s ∈ a.domain)
    (hi : s ∈ D i) : a.den i s * T s (a.value s) = T s (a.num i s) := by
  rw [a.value_of_mem hs, map_smul, smul_eq_mul, mul_left_comm,
    h.cross hi hs.choose_spec.1, ← mul_assoc, inv_mul_cancel₀ hs.choose_spec.2, one_mul]

/-- When regular observations separate values, the denominator clears the family
itself on the entire overlap, including the zeros of this denominator. -/
theorem clear_of_separating (a : MeromorphicExhaustion V D) {s : E}
    (hsep : ∀ x y : V s, (∀ T, a.Regular T → T s x = T s y) → x = y)
    (i : ℕ) (hs : s ∈ a.domain) (hi : s ∈ D i) :
    a.den i s • a.value s = a.num i s := by
  refine hsep _ _ fun T h => ?_
  rw [map_smul, smul_eq_mul, h.clear i hs hi]

theorem Regular.differentiableOn (h : a.Regular T) :
    DifferentiableOn ℂ (fun s => T s (a.value s)) a.domain := by
  intro s hs
  obtain ⟨n, hn, hd⟩ := (show ∃ n, s ∈ D n ∧ a.den n s ≠ 0 from hs)
  have hf := ((a.entire n s).inv hd).mul
    ((h n s hn).differentiableAt ((a.isOpen n).mem_nhds hn))
  apply DifferentiableAt.differentiableWithinAt
  refine hf.congr_of_eventuallyEq ?_
  filter_upwards [(a.isOpen n).mem_nhds hn, (a.entire n).continuous.continuousAt.eventually_ne hd,
    a.isOpen_domain.mem_nhds hs] with t ht ht' ht''
  change T t (a.value t) = (a.den n t)⁻¹ * T t (a.num n t)
  rw [← h.clear n ht'' ht, inv_mul_cancel_left₀ ht']

variable {X : Type w} [NormedAddCommGroup X] [NormedSpace ℂ X] {p : X → E}

/-- Each denominator must remain nonzero as a function on the parameter space
of the restriction. It can vanish at individual points. -/
def AdmissibleMap (a : MeromorphicExhaustion V D) (p : X → E) : Prop :=
  Differentiable ℂ p ∧ ∀ n, a.den n ∘ p ≠ 0

theorem AdmissibleMap.dense (hp : a.AdmissibleMap p) : Dense (p ⁻¹' a.domain) := by
  rw [dense_iff_inter_open]
  rintro U hU ⟨x, hx⟩
  obtain ⟨n, hn⟩ := a.cover (p x)
  have hd := SeveralComplex.dense_ne_zero ((a.entire n).comp hp.1) (hp.2 n)
  obtain ⟨z, hne, hz, hz'⟩ :=
    hd.exists_mem_open (hU.inter ((a.isOpen n).preimage hp.1.continuous)) ⟨x, hx, hn⟩
  exact ⟨z, hz, n, hz', hne⟩

theorem Regular.meromorphic_comp (h : a.Regular T) (hp : a.AdmissibleMap p) :
    IsMeromorphicOn 𝓘(ℂ, X) (fun x => T (p x) (a.value (p x))) (p ⁻¹' a.domain) := by
  refine ⟨a.isOpen_domain.preimage hp.1.continuous, hp.dense,
    isHolomorphicOn_iff_differentiableOn_scalar.mpr
      (h.differentiableOn.comp hp.1.differentiableOn (mapsTo_preimage _ _)), fun x => ?_⟩
  obtain ⟨n, hn⟩ := a.cover (p x)
  obtain ⟨r, hr, hb⟩ :=
    isOpen_iff.mp ((a.isOpen n).preimage hp.1.continuous) x hn
  have hd := (a.entire n).comp hp.1
  refine ⟨ball x r, isOpen_ball, (convex_ball x r).isConnected ⟨x, mem_ball_self hr⟩,
    mem_ball_self hr, a.den n ∘ p, fun y => T (p y) (a.num n (p y)),
    hd.differentiableOn.mdifferentiableOn, ?_, ?_, fun y hy => h.clear n hy.1 (hb hy.2)⟩
  · obtain ⟨y, hy, hy'⟩ := (SeveralComplex.dense_ne_zero hd (hp.2 n)).exists_mem_open isOpen_ball
      ⟨x, mem_ball_self hr⟩
    exact ⟨y, hy', hy⟩
  · exact isHolomorphicOn_iff_differentiableOn_scalar.mpr
      ((h n).comp hp.1.differentiableOn hb)

theorem Regular.meromorphic (h : a.Regular T) :
    IsMeromorphicOn 𝓘(ℂ, E) (fun s => T s (a.value s)) a.domain :=
  h.meromorphic_comp (p := id) ⟨differentiable_id, a.nonzero⟩

theorem AdmissibleMap.eventually_ne {p : ℂ → E} (hp : a.AdmissibleMap p) (n : ℕ) (z : ℂ) :
    ∀ᶠ y in 𝓝[≠] z, a.den n (p y) ≠ 0 := by
  have hd := (a.entire n).comp hp.1
  have ha := hd.differentiableOn.analyticOnNhd isOpen_univ z (mem_univ _)
  exact ha.eventually_eq_zero_or_eventually_ne_zero.resolve_left
    (fun h => hp.2 n (SeveralComplex.eq_zero_of_eventuallyEq_zero hd (c := z) h))

theorem AdmissibleMap.eventually_mem {p : ℂ → E} (hp : a.AdmissibleMap p) (z : ℂ) :
    ∀ᶠ y in 𝓝[≠] z, p y ∈ a.domain := by
  obtain ⟨n, hn⟩ := a.cover (p z)
  filter_upwards [hp.eventually_ne n z, mem_nhdsWithin_of_mem_nhds
    (((a.isOpen n).preimage hp.1.continuous).mem_nhds hn)] with y hy hym
  exact ⟨n, hym, hy⟩

/-- On an admissible complex curve the chosen values give a one-variable
meromorphic function in the punctured-neighborhood sense. -/
theorem Regular.meromorphicOn_curve {p : ℂ → E} (h : a.Regular T) (hp : a.AdmissibleMap p) :
    MeromorphicOn (fun z => T (p z) (a.value (p z))) univ := by
  intro z _
  obtain ⟨n, hn⟩ := a.cover (p z)
  have ho := (a.isOpen n).preimage hp.1.continuous
  have hd := (a.entire n).comp hp.1
  have hf := (h n).comp hp.1.differentiableOn (mapsTo_preimage p (D n))
  refine ((hf.analyticOnNhd ho z hn).meromorphicAt.div
    (hd.differentiableOn.analyticOnNhd isOpen_univ z (mem_univ _)).meromorphicAt).congr ?_
  filter_upwards [hp.eventually_ne n z, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hn)] with y hy hym
  change T (p y) (a.num n (p y)) / a.den n (p y) = _
  rw [← h.clear n ⟨n, hym, hy⟩ hym, mul_div_cancel_left₀ _ hy]

/-- Any countable family of denominators admits a dense set of common nonzero
values. A complex line passing through such a value is admissible. -/
theorem dense_common [CompleteSpace E] (a : MeromorphicExhaustion V D) :
    Dense (⋂ n, {s | a.den n s ≠ 0}) :=
  dense_iInter_of_isOpen (fun n => isOpen_ne_fun (a.entire n).continuous continuous_const)
    (fun n => SeveralComplex.dense_ne_zero (a.entire n) (a.nonzero n))

theorem admissibleMap_line (a : MeromorphicExhaustion V D) (s : E) {t : E}
    (ht : t ∈ ⋂ n, {z | a.den n z ≠ 0}) :
    a.AdmissibleMap (fun z : ℂ => s + z • (t - s)) := by
  refine ⟨(differentiable_id.smul_const _).const_add _, fun n he => ?_⟩
  apply (mem_iInter.mp ht n : a.den n t ≠ 0)
  simpa using congrFun he 1

end MeromorphicExhaustion

end Langlands.Analysis.Meromorphic
