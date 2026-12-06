import Langlands.Representation.NormalizedIntertwining.Basic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dual.Lemmas
import Langlands.Representation.NormalizedIntertwining.RegularEvalAnalytic

/-!
# Analytic dependence of the Library's regular functions on the parameter

The regular functions `b(χ_t)` of `RegularFunction T ι` are entire functions of `t ∈ ℂ^ι`;
finite expansions `∑ c_l(t) • w_l` with entire coefficients vanish identically as soon as
they vanish on a nonempty open set.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Set Filter _root_.Topology Plancherel

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

/-- A common dominant chamber for the usual block order, with cutoff `c`. -/
def convergenceRegion (m : ℕ) (c : ℝ) : Set (Fin m → ℂ) :=
  {s | ∀ i j, i < j → c < (s i - s j).re}

/-- The finitely many strict real-part inequalities define an open set. -/
theorem isOpen_convergenceRegion (m : ℕ) (c : ℝ) : IsOpen (convergenceRegion m c) := by
  have h : convergenceRegion m c =
      ⋂ (i : Fin m) (j : Fin m) (_ : i < j), {s : Fin m → ℂ | c < (s i - s j).re} := by
    ext s
    simp only [convergenceRegion, mem_ofPred_eq, mem_iInter]
  rw [h]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_lt continuous_const ?_
  exact Complex.continuous_re.comp ((continuous_apply i).sub (continuous_apply j))

/-- Real parameters with sufficiently large successive gaps lie in the chamber. -/
theorem convergenceRegion_nonempty (m : ℕ) (c : ℝ) :
    (convergenceRegion m c).Nonempty := by
  let k := max c 0 + 1
  have hk : 0 < k := by dsimp [k]; linarith [le_max_right c 0]
  have hck : c < k := by dsimp [k]; linarith [le_max_left c 0]
  refine ⟨fun i => ((-(k * i.val) : ℝ) : ℂ), ?_⟩
  intro i j hij
  simp only [Complex.sub_re, Complex.ofReal_re]
  have hij' : i.val + 1 ≤ j.val := hij
  have hcast : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij'
  linarith [mul_le_mul_of_nonneg_left hcast hk.le]

section Entire

variable {ι : Type} [Fintype ι]

/-- A complex function of the parameter `t ∈ ℂ^ι` that is analytic everywhere. -/
def IsEntire (c : (ι → ℂ) → ℂ) : Prop :=
  AnalyticOnNhd ℂ c univ

theorem IsEntire.const (a : ℂ) : IsEntire (fun _ : ι → ℂ => a) :=
  analyticOnNhd_const

theorem IsEntire.add {c d : (ι → ℂ) → ℂ} (hc : IsEntire c) (hd : IsEntire d) :
    IsEntire (fun t => c t + d t) :=
  AnalyticOnNhd.add hc hd

theorem IsEntire.sub {c d : (ι → ℂ) → ℂ} (hc : IsEntire c) (hd : IsEntire d) :
    IsEntire (fun t => c t - d t) :=
  AnalyticOnNhd.sub hc hd

theorem IsEntire.neg {c : (ι → ℂ) → ℂ} (hc : IsEntire c) : IsEntire (fun t => -c t) :=
  AnalyticOnNhd.neg hc

theorem IsEntire.mul {c d : (ι → ℂ) → ℂ} (hc : IsEntire c) (hd : IsEntire d) :
    IsEntire (fun t => c t * d t) :=
  AnalyticOnNhd.mul hc hd

theorem IsEntire.finsetProd {κ : Type*} (S : Finset κ) {c : κ → (ι → ℂ) → ℂ}
    (hc : ∀ k ∈ S, IsEntire (c k)) : IsEntire (fun t => ∏ k ∈ S, c k t) := by
  have h := Finset.analyticOnNhd_prod (𝕜 := ℂ) S hc
  intro t ht
  have := h t ht
  convert this using 1
  funext u
  rw [Finset.prod_apply]

theorem IsEntire.finsetSum {κ : Type*} (S : Finset κ) {c : κ → (ι → ℂ) → ℂ}
    (hc : ∀ k ∈ S, IsEntire (c k)) : IsEntire (fun t => ∑ k ∈ S, c k t) := by
  have h := Finset.analyticOnNhd_sum (𝕜 := ℂ) S hc
  intro t ht
  have := h t ht
  convert this using 1
  funext u
  rw [Finset.sum_apply]

/-- Precomposition with a continuous linear change of parameter. -/
theorem IsEntire.comp_clm {κ : Type} [Fintype κ] {c : (ι → ℂ) → ℂ} (hc : IsEntire c)
    (L : (κ → ℂ) →L[ℂ] (ι → ℂ)) : IsEntire (fun t => c (L t)) :=
  fun t _ => (hc (L t) (mem_univ _)).comp (L.analyticAt t)

/-- The coordinate functions are entire. -/
theorem IsEntire.coord (i : ι) : IsEntire (fun t : ι → ℂ => t i) :=
  fun t _ => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : ι => ℂ) i).analyticAt t

theorem IsEntire.cexp {c : (ι → ℂ) → ℂ} (hc : IsEntire c) :
    IsEntire (fun t => Complex.exp (c t)) :=
  fun t ht => (hc t ht).cexp'

/-- The identity theorem: an entire function vanishing on a nonempty open set vanishes. -/
theorem IsEntire.eq_zero_of_eqOn_open {c : (ι → ℂ) → ℂ} (hc : IsEntire c) {U : Set (ι → ℂ)}
    (hU : IsOpen U) (hne : U.Nonempty) (hz : EqOn c 0 U) (t : ι → ℂ) : c t = 0 := by
  obtain ⟨t₀, ht₀⟩ := hne
  have hev : c =ᶠ[𝓝 t₀] 0 := Filter.eventuallyEq_of_mem (hU.mem_nhds ht₀) hz
  exact hc.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ t₀) hev
    (mem_univ t)

/-- The nonvanishing set of an entire function that is not identically zero is dense. -/
theorem IsEntire.dense_ne_zero {c : (ι → ℂ) → ℂ} (hc : IsEntire c) (h : ∃ t, c t ≠ 0) :
    Dense {t | c t ≠ 0} := by
  rw [dense_iff_inter_open]
  intro U hU hne
  by_contra hcon
  rw [not_nonempty_iff_eq_empty] at hcon
  obtain ⟨t, ht⟩ := h
  apply ht
  refine hc.eq_zero_of_eqOn_open hU hne (fun u hu => ?_) t
  by_contra hu'
  have : u ∈ U ∩ {t | c t ≠ 0} := ⟨hu, hu'⟩
  rw [hcon] at this
  exact this

theorem IsEntire.isOpen_ne_zero {c : (ι → ℂ) → ℂ} (hc : IsEntire c) :
    IsOpen {t | c t ≠ 0} := by
  have hcont : Continuous c :=
    continuous_iff_continuousAt.mpr fun t => (hc t (mem_univ t)).continuousAt
  exact isOpen_ne_fun hcont continuous_const

end Entire

section Regular

variable {ι : Type} [Fintype ι]

/-- The regular functions of the Library are entire functions of the parameter. -/
theorem isEntire_regularEval (b : RegularFunction T ι) : IsEntire (regularEval T b) :=
  analyticOnNhd_regularEval T b

end Regular

section Families

variable {ι : Type} [Fintype ι] {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- A family `t ↦ ∑ c_l(t) • w_l` of vectors with finitely many entire coefficients. -/
def IsEntireFamily (E : (ι → ℂ) → W) : Prop :=
  ∃ (n : ℕ) (c : Fin n → (ι → ℂ) → ℂ) (w : Fin n → W),
    (∀ l, IsEntire (c l)) ∧ ∀ t, E t = ∑ l, c l t • w l

theorem IsEntireFamily.const (w : W) : IsEntireFamily (fun _ : ι → ℂ => w) :=
  ⟨1, fun _ _ => 1, fun _ => w, fun _ => IsEntire.const 1, fun t => by simp⟩

theorem IsEntireFamily.add {E E' : (ι → ℂ) → W} (hE : IsEntireFamily E)
    (hE' : IsEntireFamily E') : IsEntireFamily (fun t => E t + E' t) := by
  obtain ⟨n, c, w, hc, h⟩ := hE
  obtain ⟨n', c', w', hc', h'⟩ := hE'
  refine ⟨n + n', Fin.append c c', Fin.append w w', fun l => ?_, fun t => ?_⟩
  · refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · rw [Fin.append_left]; exact hc l
    · rw [Fin.append_right]; exact hc' l
  · show E t + E' t = _
    rw [h, h', Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]

theorem IsEntireFamily.smul {E : (ι → ℂ) → W} (hE : IsEntireFamily E) {a : (ι → ℂ) → ℂ}
    (ha : IsEntire a) : IsEntireFamily (fun t => a t • E t) := by
  obtain ⟨n, c, w, hc, h⟩ := hE
  refine ⟨n, fun l t => a t * c l t, w, fun l => ha.mul (hc l), fun t => ?_⟩
  show a t • E t = _
  rw [h, Finset.smul_sum]
  simp only [smul_smul]

theorem IsEntireFamily.neg {E : (ι → ℂ) → W} (hE : IsEntireFamily E) :
    IsEntireFamily (fun t => -E t) := by
  have := hE.smul (IsEntire.const (-1))
  simpa using this

theorem IsEntireFamily.sub {E E' : (ι → ℂ) → W} (hE : IsEntireFamily E)
    (hE' : IsEntireFamily E') : IsEntireFamily (fun t => E t - E' t) := by
  simpa [sub_eq_add_neg] using hE.add hE'.neg

theorem IsEntireFamily.map {W' : Type*} [AddCommGroup W'] [Module ℂ W'] {E : (ι → ℂ) → W}
    (hE : IsEntireFamily E) (A : W →ₗ[ℂ] W') : IsEntireFamily (fun t => A (E t)) := by
  obtain ⟨n, c, w, hc, h⟩ := hE
  exact ⟨n, c, fun l => A (w l), hc, fun t => by simp [h, map_sum, map_smul]⟩

theorem IsEntireFamily.sum {κ : Type*} (S : Finset κ) {E : κ → (ι → ℂ) → W}
    (hE : ∀ k ∈ S, IsEntireFamily (E k)) : IsEntireFamily (fun t => ∑ k ∈ S, E k t) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using IsEntireFamily.const (ι := ι) (0 : W)
  | insert k S hk ih =>
    simp only [Finset.sum_insert hk]
    exact (hE k (Finset.mem_insert_self k S)).add
      (ih fun k' hk' => hE k' (Finset.mem_insert_of_mem hk'))

/-- The identity theorem for entire families. -/
theorem IsEntireFamily.eq_zero_of_eqOn_open {E : (ι → ℂ) → W} (hE : IsEntireFamily E)
    {U : Set (ι → ℂ)} (hU : IsOpen U) (hne : U.Nonempty) (hz : ∀ t ∈ U, E t = 0)
    (t : ι → ℂ) : E t = 0 := by
  obtain ⟨n, c, w, hc, h⟩ := hE
  rw [← Module.forall_dual_apply_eq_zero_iff ℂ (E t)]
  intro φ
  have hφ : IsEntire (fun u => φ (E u)) := by
    have : (fun u => φ (E u)) = fun u => ∑ l ∈ Finset.univ, c l u * φ (w l) := by
      funext u; rw [h u, map_sum]; simp [map_smul]
    rw [this]
    exact IsEntire.finsetSum _ fun l _ => (hc l).mul (IsEntire.const _)
  exact hφ.eq_zero_of_eqOn_open hU hne (fun u hu => by simp [hz u hu]) t

end Families

end Langlands.NormalizedIntertwining
