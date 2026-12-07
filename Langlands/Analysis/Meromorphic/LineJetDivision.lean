import Mathlib.Analysis.Meromorphic.NormalForm
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.MeanValue
import Langlands.Analysis.Meromorphic.ImaginaryHyperplaneDivision

/-! # Division by a holomorphic function along complex lines

Let `G : V → X → ℂ` be a family of functions on a set `X` depending holomorphically on a parameter
`ν` in a finite-dimensional complex space `V`, and let `a`, `p` be holomorphic functions of `ν`
with `p` not identically zero near `ν₀`. Suppose that, along every complex line, the vanishing of
a combination of the jets of a companion family `Gc` forces the vanishing of the same combination
of the jets of `G`, and that `a • Gc` is divisible by `p`. Then `a • G` is divisible by `p` near
`ν₀`, and the quotient `H` is, at every point, a finite combination of the jets of `G` along one
fixed direction `e`.

The quotient is the circle average `H ν = circleAverage (ζ ↦ a G / p (ν + ζ • e)) 0 ρ`; it is
holomorphic in `ν` because the circle avoids the zeros of `p`. Its values are computed on the
complex line through `ν` in direction `e`, where one-variable analytic orders apply. -/

noncomputable section

open Set Filter Metric
open scoped Topology

set_option autoImplicit false

namespace Langlands.Analysis.Meromorphic

/-- The `j`-th derivative at `t = 0` of `t ↦ G (ν + t • e) x`, the `j`-th jet of the family `G`
at `ν` along the complex line through `ν` in direction `e`. -/
def lineJet {V X : Type*} [AddCommGroup V] [Module ℂ V] (G : V → X → ℂ) (ν e : V)
    (j : ℕ) : X → ℂ :=
  fun x => iteratedDeriv j (fun t : ℂ => G (ν + t • e) x) 0

namespace LineJet

/-! ## One complex variable -/

section OneVariable

/-- The Leibniz rule for iterated derivatives of a product, with the coefficients written in front
of the derivatives of the first factor. -/
theorem iteratedDeriv_mul_eq_sum {F₁ F₂ : ℂ → ℂ} {z : ℂ} (h₁ : AnalyticAt ℂ F₁ z)
    (h₂ : AnalyticAt ℂ F₂ z) (j : ℕ) :
    iteratedDeriv j (fun t => F₁ t * F₂ t) z =
      ∑ i ∈ Finset.range (j + 1), ((j.choose i : ℂ) * iteratedDeriv (j - i) F₂ z) *
        iteratedDeriv i F₁ z := by
  rw [iteratedDeriv_fun_mul h₁.contDiffAt h₂.contDiffAt]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- At a point where an analytic function `P` does not vanish identically, the derivatives of `P`
below its order vanish and the derivative of order equal to its order does not. -/
theorem iteratedDeriv_eq_zero_of_lt_and_ne_zero {P : ℂ → ℂ} {z : ℂ} (hP : AnalyticAt ℂ P z)
    (hP0 : ¬ ∀ᶠ t in 𝓝 z, P t = 0) :
    (∀ i < analyticOrderNatAt P z, iteratedDeriv i P z = 0) ∧
      iteratedDeriv (analyticOrderNatAt P z) P z ≠ 0 := by
  have htop : analyticOrderAt P z ≠ ⊤ := fun h => hP0 (analyticOrderAt_eq_top.mp h)
  have hk : (analyticOrderNatAt P z : ℕ∞) = analyticOrderAt P z :=
    Nat.cast_analyticOrderNatAt htop
  have hlow : ∀ i < analyticOrderNatAt P z, iteratedDeriv i P z = 0 :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hP).mp hk.le
  refine ⟨hlow, fun hkz => ?_⟩
  have hle : ((analyticOrderNatAt P z + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt P z := by
    refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hP).mpr fun i hi => ?_
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact hlow i hi
    · exact hkz
  rw [← hk] at hle
  exact absurd (Nat.cast_le.mp hle) (by omega)

/-- If the derivatives of `P` below order `k` vanish at `z`, so do those of `P * F`. -/
theorem iteratedDeriv_mul_eq_zero_of_lt {P F : ℂ → ℂ} {z : ℂ} (hP : AnalyticAt ℂ P z)
    (hF : AnalyticAt ℂ F z) {k : ℕ} (hlow : ∀ i < k, iteratedDeriv i P z = 0) {j : ℕ}
    (hj : j < k) : iteratedDeriv j (fun t => P t * F t) z = 0 := by
  rw [iteratedDeriv_fun_mul hP.contDiffAt hF.contDiffAt]
  refine Finset.sum_eq_zero fun i hi => ?_
  have hik : i < k := by rw [Finset.mem_range] at hi; omega
  rw [hlow i hik]
  ring

/-- If the derivatives of `P` below order `k` vanish at `z`, the `k`-th derivative of `P * F` at
`z` is `P⁽ᵏ⁾(z) F(z)`. -/
theorem iteratedDeriv_mul_eq_of_forall_lt {P F : ℂ → ℂ} {z : ℂ} (hP : AnalyticAt ℂ P z)
    (hF : AnalyticAt ℂ F z) {k : ℕ} (hlow : ∀ i < k, iteratedDeriv i P z = 0) :
    iteratedDeriv k (fun t => P t * F t) z = iteratedDeriv k P z * F z := by
  rw [iteratedDeriv_fun_mul hP.contDiffAt hF.contDiffAt, Finset.sum_range_succ,
    Finset.sum_eq_zero fun i hi => by rw [hlow i (Finset.mem_range.mp hi)]; ring]
  simp

/-- One-variable division: if the derivatives of `Φ` at `z` vanish below the order of `P` at `z`,
then `Φ = P * g` near `z` for a function `g` analytic at `z`. -/
theorem exists_analyticAt_eq_mul {Φ P : ℂ → ℂ} {z : ℂ} (hΦ : AnalyticAt ℂ Φ z)
    (hP : AnalyticAt ℂ P z) (hP0 : ¬ ∀ᶠ t in 𝓝 z, P t = 0)
    (hvan : ∀ i < analyticOrderNatAt P z, iteratedDeriv i Φ z = 0) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ Φ =ᶠ[𝓝 z] fun t => P t * g t := by
  have htop : analyticOrderAt P z ≠ ⊤ := fun h => hP0 (analyticOrderAt_eq_top.mp h)
  obtain ⟨π₁, hπa, hπne, hPeq⟩ := hP.analyticOrderAt_ne_top.mp htop
  have hle : (analyticOrderNatAt P z : ℕ∞) ≤ analyticOrderAt Φ z :=
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hΦ).mpr hvan
  obtain ⟨φ₁, hφa, hΦeq⟩ := (natCast_le_analyticOrderAt hΦ).mp hle
  refine ⟨fun t => φ₁ t / π₁ t, hφa.div hπa hπne, ?_⟩
  filter_upwards [hΦeq, hPeq, hπa.continuousAt.eventually_ne hπne] with t h1 h2 h3
  rw [h1, h2]
  simp only [smul_eq_mul]
  field_simp

end OneVariable

/-! ## Restriction to complex lines -/

section Slices

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- The restriction of a function holomorphic on an open set to a complex line is analytic at
every parameter whose point lies in the open set. -/
theorem analyticAt_slice {F : V → ℂ} {W : Set V} (hW : IsOpen W) (hF : DifferentiableOn ℂ F W)
    {ν e : V} {t : ℂ} (ht : ν + t • e ∈ W) : AnalyticAt ℂ (fun s : ℂ => F (ν + s • e)) t := by
  have hcont : Continuous fun s : ℂ => ν + s • e := by fun_prop
  refine DifferentiableOn.analyticAt (s := (fun s : ℂ => ν + s • e) ⁻¹' W) ?_
    ((hW.preimage hcont).mem_nhds ht)
  exact hF.comp (by fun_prop : Differentiable ℂ fun s : ℂ => ν + s • e).differentiableOn
    (fun s hs => hs)

/-- The jets at the point `ν + z • e` along `e` are the derivatives at `z` of the restriction to
the line through `ν`. -/
theorem lineJet_add_smul {X : Type*} (G : V → X → ℂ) (ν e : V) (z : ℂ) (i : ℕ)
    (x : X) :
    lineJet G (ν + z • e) e i x = iteratedDeriv i (fun t : ℂ => G (ν + t • e) x) z := by
  have h : (fun t : ℂ => G (ν + z • e + t • e) x) = fun t => G (ν + (z + t) • e) x := by
    funext t
    rw [add_smul, add_assoc]
  unfold lineJet
  rw [h]
  have hc := congrFun (iteratedDeriv_comp_const_add i (fun s : ℂ => G (ν + s • e) x) z) 0
  simp only [add_zero] at hc
  exact hc

variable {X Y : Type*}

/-- Local division along a line: at a point of the line through `ν` in direction `e` where `p`
does not vanish identically on the line, the restriction of `G x * a` is the restriction of `p`
times a function analytic at that point. -/
theorem exists_analyticAt_slice_eq_mul {G : V → X → ℂ} {Gc : V → Y → ℂ} {a p : V → ℂ}
    {W : Set V} (hW : IsOpen W) (hG : ∀ x, DifferentiableOn ℂ (fun ν => G ν x) W)
    (hGc : ∀ y, DifferentiableOn ℂ (fun ν => Gc ν y) W)
    (ha : DifferentiableOn ℂ a W) (hp : DifferentiableOn ℂ p W)
    (hdet : ∀ μ ∈ W, ∀ e : V, ∀ (N : ℕ) (c : ℕ → ℂ),
      (∀ y, ∑ i ∈ Finset.range N, c i * lineJet Gc μ e i y = 0) →
        ∀ x, ∑ i ∈ Finset.range N, c i * lineJet G μ e i x = 0)
    (hct : ∀ y, ∃ h : V → ℂ, DifferentiableOn ℂ h W ∧ ∀ μ ∈ W, a μ * Gc μ y = p μ * h μ)
    {ν e : V} {z : ℂ} (hz : ν + z • e ∈ W) (hP0 : ¬ ∀ᶠ t in 𝓝 z, p (ν + t • e) = 0) (x : X) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧
      (fun t : ℂ => G (ν + t • e) x * a (ν + t • e)) =ᶠ[𝓝 z] fun t => p (ν + t • e) * g t := by
  have hPa : AnalyticAt ℂ (fun t : ℂ => p (ν + t • e)) z := analyticAt_slice hW hp hz
  have hAa : AnalyticAt ℂ (fun t : ℂ => a (ν + t • e)) z := analyticAt_slice hW ha hz
  have hGa : ∀ x, AnalyticAt ℂ (fun t : ℂ => G (ν + t • e) x) z := fun x =>
    analyticAt_slice hW (hG x) hz
  have hGca : ∀ y, AnalyticAt ℂ (fun t : ℂ => Gc (ν + t • e) y) z := fun y =>
    analyticAt_slice hW (hGc y) hz
  obtain ⟨hlow, -⟩ := iteratedDeriv_eq_zero_of_lt_and_ne_zero hPa hP0
  refine exists_analyticAt_eq_mul (Φ := fun t : ℂ => G (ν + t • e) x * a (ν + t • e))
    ((hGa x).mul hAa) hPa hP0 fun j hj => ?_
  set c : ℕ → ℂ := fun i =>
    (j.choose i : ℂ) * iteratedDeriv (j - i) (fun t : ℂ => a (ν + t • e)) z with hc
  have hsumG : iteratedDeriv j (fun t : ℂ => G (ν + t • e) x * a (ν + t • e)) z =
      ∑ i ∈ Finset.range (j + 1), c i * lineJet G (ν + z • e) e i x := by
    rw [iteratedDeriv_mul_eq_sum (hGa x) hAa]
    simp only [lineJet_add_smul, hc]
  have hsumGc : ∀ y, iteratedDeriv j (fun t : ℂ => Gc (ν + t • e) y * a (ν + t • e)) z =
      ∑ i ∈ Finset.range (j + 1), c i * lineJet Gc (ν + z • e) e i y := by
    intro y
    rw [iteratedDeriv_mul_eq_sum (hGca y) hAa]
    simp only [lineJet_add_smul, hc]
  rw [hsumG]
  refine hdet _ hz e (j + 1) c (fun y => ?_) x
  rw [← hsumGc y]
  obtain ⟨h, hh, hpe⟩ := hct y
  have heq : (fun t : ℂ => Gc (ν + t • e) y * a (ν + t • e)) =ᶠ[𝓝 z]
      fun t => p (ν + t • e) * h (ν + t • e) := by
    have hopen : IsOpen ((fun t : ℂ => ν + t • e) ⁻¹' W) := hW.preimage (by fun_prop)
    filter_upwards [hopen.mem_nhds hz] with t ht
    rw [mul_comm]
    exact hpe _ ht
  rw [heq.iteratedDeriv_eq j]
  exact iteratedDeriv_mul_eq_zero_of_lt hPa (analyticAt_slice hW hh hz) hlow hj

end Slices

end LineJet

open LineJet

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {X Y : Type*}

/-- **Division along lines with jet detection.** Let `G`, `Gc`, `a`, `p` be holomorphic in
`ν ∈ W₁`, with `p` not identically zero near `ν₀ ∈ W₁`. Assume that along every line the vanishing
of a combination of the jets of `Gc` forces the vanishing of the same combination of the jets of
`G`, and that every `a • Gc (·) y` is `p` times a holomorphic function. Then near `ν₀` there is a
family `H`, holomorphic in `ν`, with `p • H = a • G`, and a direction `e` such that every `H ν` is
a finite combination of the jets `lineJet G ν e i`. -/
theorem exists_lineJet_division [FiniteDimensional ℂ V] {G : V → X → ℂ} {Gc : V → Y → ℂ}
    {a p : V → ℂ} {W₁ : Set V} {ν₀ : V} (hW₁ : IsOpen W₁) (hν₀ : ν₀ ∈ W₁)
    (hG : ∀ x, DifferentiableOn ℂ (fun ν => G ν x) W₁)
    (hGc : ∀ y, DifferentiableOn ℂ (fun ν => Gc ν y) W₁)
    (ha : DifferentiableOn ℂ a W₁) (hp : DifferentiableOn ℂ p W₁)
    (hpne : ∃ᶠ ν in 𝓝 ν₀, p ν ≠ 0)
    (hdet : ∀ μ ∈ W₁, ∀ e : V, ∀ (N : ℕ) (c : ℕ → ℂ),
      (∀ y, ∑ i ∈ Finset.range N, c i * lineJet Gc μ e i y = 0) →
        ∀ x, ∑ i ∈ Finset.range N, c i * lineJet G μ e i x = 0)
    (hct : ∀ y, ∃ h : V → ℂ, DifferentiableOn ℂ h W₁ ∧ ∀ μ ∈ W₁, a μ * Gc μ y = p μ * h μ) :
    ∃ W ∈ 𝓝 ν₀, ∃ H : V → X → ℂ, (∀ x, DifferentiableOn ℂ (fun ν => H ν x) W) ∧
      (∀ ν ∈ W, ∀ x, p ν * H ν x = a ν * G ν x) ∧
      ∃ e : V, ∀ ν ∈ W, ∃ (N : ℕ) (c : ℕ → ℂ), ∀ x,
        H ν x = ∑ i ∈ Finset.range N, c i * lineJet G ν e i x := by
  let _ : MeasurableSpace V := borel V
  have _ : BorelSpace V := ⟨rfl⟩
  obtain ⟨R, hR, hRW⟩ := Metric.isOpen_iff.mp hW₁ ν₀ hν₀
  obtain ⟨ν₂, hpν₂, hν₂⟩ := (hpne.and_eventually (ball_mem_nhds ν₀ (half_pos hR))).exists
  set e : V := ν₂ - ν₀ with he
  have hen : ‖e‖ < R / 2 := by rw [he, ← dist_eq_norm]; exact hν₂
  -- Lines through points near `ν₀` stay in `W₁` for parameters in the unit disc.
  have hmem : ∀ ν ∈ ball ν₀ (R / 2), ∀ t : ℂ, ‖t‖ < 1 → ν + t • e ∈ W₁ := by
    intro ν hν t ht
    apply hRW
    rw [mem_ball, dist_eq_norm] at hν ⊢
    have hte : ‖t‖ * ‖e‖ < R / 2 :=
      lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.le) hen
    calc ‖ν + t • e - ν₀‖ = ‖(ν - ν₀) + t • e‖ := by congr 1; abel
      _ ≤ ‖ν - ν₀‖ + ‖t‖ * ‖e‖ := (norm_add_le _ _).trans (by rw [norm_smul])
      _ < R := by linarith
  have hmem₀ : ∀ t : ℂ, ‖t‖ < 2 → ν₀ + t • e ∈ W₁ := by
    intro t ht
    apply hRW
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
    calc ‖t‖ * ‖e‖ ≤ 2 * ‖e‖ := mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)
      _ < R := by linarith
  -- The restriction of `p` is nonzero on a sufficiently small punctured neighbourhood of `0`.
  have hf₀ : AnalyticOnNhd ℂ (fun t : ℂ => p (ν₀ + t • e)) (ball 0 2) := fun t ht =>
    analyticAt_slice hW₁ hp (hmem₀ t (by simpa using ht))
  have hf₀1 : p (ν₀ + (1 : ℂ) • e) ≠ 0 := by simpa [he] using hpν₂
  have hnot : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), p (ν₀ + t • e) = 0 := by
    intro h
    have hz := hf₀.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 2).isPreconnected (mem_ball_self two_pos) h
    exact hf₀1 (hz (by simp : (1 : ℂ) ∈ ball (0 : ℂ) 2))
  have hpunct : ∀ᶠ t in 𝓝[≠] (0 : ℂ), p (ν₀ + t • e) ≠ 0 :=
    ((hf₀ 0 (mem_ball_self two_pos)).eventually_eq_zero_or_eventually_ne_zero).resolve_left hnot
  obtain ⟨ε, hε, hεball⟩ := Metric.mem_nhdsWithin_iff.mp hpunct
  set ρ : ℝ := min (ε / 2) (1 / 2) with hρ
  have hρpos : 0 < ρ := lt_min (half_pos hε) one_half_pos
  have hρε : ρ < ε := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hρ1 : ρ < 1 := lt_of_le_of_lt (min_le_right _ _) one_half_lt_one
  -- A neighbourhood `ball ν₀ δ` whose circles `ν + ρ e^{iθ} e` avoid the zeros of `p`.
  set O : Set V := W₁ ∩ p ⁻¹' {0}ᶜ with hO
  have hOopen : IsOpen O := hp.continuousOn.isOpen_inter_preimage hW₁ isOpen_compl_singleton
  set K : Set V := (fun ζ : ℂ => ν₀ + ζ • e) '' sphere 0 ρ with hK
  have hKc : IsCompact K := (isCompact_sphere 0 ρ).image (by fun_prop)
  have hKO : K ⊆ O := by
    rintro _ ⟨ζ, hζ, rfl⟩
    have hζn : ‖ζ‖ = ρ := by simpa using hζ
    refine ⟨hmem₀ ζ (by linarith), ?_⟩
    have : ζ ∈ ball (0 : ℂ) ε ∩ {0}ᶜ := by
      refine ⟨by simpa [hζn] using hρε, ?_⟩
      intro h0
      rw [mem_singleton_iff] at h0
      rw [h0, norm_zero] at hζn
      exact hρpos.ne hζn
    exact hεball this
  obtain ⟨δ', hδ', hδO⟩ := hKc.exists_thickening_subset_open hOopen hKO
  set δ : ℝ := min δ' (R / 2) with hδ
  have hδpos : 0 < δ := lt_min hδ' (half_pos hR)
  have hsph : ∀ ν ∈ ball ν₀ δ, ∀ ζ ∈ sphere (0 : ℂ) ρ, ν + ζ • e ∈ O := by
    intro ν hν ζ hζ
    apply hδO
    rw [Metric.mem_thickening_iff]
    refine ⟨ν₀ + ζ • e, ⟨ζ, hζ, rfl⟩, ?_⟩
    rw [dist_add_right]
    exact lt_of_lt_of_le hν (min_le_left _ _)
  have hνR : ∀ ν ∈ ball ν₀ δ, ν ∈ ball ν₀ (R / 2) := fun ν hν =>
    ball_subset_ball (min_le_right _ _) hν
  -- The quotient, as a circle average.
  set H : V → X → ℂ := fun ν x =>
    Real.circleAverage (fun ζ => G (ν + ζ • e) x * a (ν + ζ • e) / p (ν + ζ • e)) 0 ρ with hH
  have hgO : ∀ x, DifferentiableOn ℂ (fun μ => G μ x * a μ / p μ) O := fun x μ hμ => by
    simp only [div_eq_mul_inv]
    exact (((hG x μ hμ.1).mono inter_subset_left).mul ((ha μ hμ.1).mono inter_subset_left)).mul
      (((hp μ hμ.1).mono inter_subset_left).inv hμ.2)
  have hHdiff : ∀ x, DifferentiableOn ℂ (fun ν => H ν x) (ball ν₀ δ) := by
    intro x ν hν
    refine (ImaginaryHyperplane.differentiableAt_circleAverage_comp_add hOopen (hgO x) e ρ
      ?_).differentiableWithinAt
    rw [abs_of_pos hρpos]
    exact hsph ν hν
  -- The restriction of `p` to the line through any `ν ∈ ball ν₀ δ` is not identically zero.
  have hballν : ∀ ν ∈ ball ν₀ δ, ∀ t ∈ ball (0 : ℂ) 1, ν + t • e ∈ W₁ := fun ν hν t ht =>
    hmem ν (hνR ν hν) t (by simpa using ht)
  have hPanν : ∀ ν ∈ ball ν₀ δ,
      AnalyticOnNhd ℂ (fun t : ℂ => p (ν + t • e)) (ball 0 1) := fun ν hν t ht =>
    analyticAt_slice hW₁ hp (hballν ν hν t ht)
  have hρmem : (ρ : ℂ) ∈ sphere (0 : ℂ) ρ := by
    simp [abs_of_pos hρpos]
  have hPnotν : ∀ ν ∈ ball ν₀ δ, ∀ z ∈ ball (0 : ℂ) 1, ¬ ∀ᶠ t in 𝓝 z, p (ν + t • e) = 0 := by
    intro ν hν z hz h
    have hzero := (hPanν ν hν).eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (convex_ball (0 : ℂ) 1).isPreconnected hz h
    refine (hsph ν hν _ hρmem).2 (hzero ?_)
    simp [abs_of_pos hρpos, hρ1]
  -- Values of the quotient, computed on the line through `ν`.
  have hval : ∀ ν ∈ ball ν₀ δ, ∀ x, ∃ F : ℂ → ℂ, AnalyticAt ℂ F 0 ∧
      (fun t : ℂ => G (ν + t • e) x * a (ν + t • e)) =ᶠ[𝓝 0]
        (fun t => p (ν + t • e) * F t) ∧ H ν x = F 0 := by
    intro ν hν x
    have hball := hballν ν hν
    have hPan := hPanν ν hν
    have hPnot := hPnotν ν hν
    have hΦan : AnalyticOnNhd ℂ (fun t : ℂ => G (ν + t • e) x * a (ν + t • e)) (ball 0 1) :=
      fun t ht => (analyticAt_slice hW₁ (hG x) (hball t ht)).mul
        (analyticAt_slice hW₁ ha (hball t ht))
    have hPsph : ∀ ζ ∈ sphere (0 : ℂ) ρ, p (ν + ζ • e) ≠ 0 := fun ζ hζ => (hsph ν hν ζ hζ).2
    have hloc : ∀ z ∈ ball (0 : ℂ) 1, ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧
        (fun t : ℂ => G (ν + t • e) x * a (ν + t • e)) =ᶠ[𝓝 z]
          fun t => p (ν + t • e) * g t := fun z hz =>
      exists_analyticAt_slice_eq_mul hW₁ hG hGc ha hp hdet hct (hball z hz) (hPnot z hz) x
    have hmero : MeromorphicOn
        (fun t : ℂ => G (ν + t • e) x * a (ν + t • e) / p (ν + t • e)) (ball 0 1) :=
      fun z hz => (hΦan z hz).meromorphicAt.div (hPan z hz).meromorphicAt
    set F : ℂ → ℂ :=
      toMeromorphicNFOn (fun t : ℂ => G (ν + t • e) x * a (ν + t • e) / p (ν + t • e))
        (ball 0 1) with hFdef
    have hF : ∀ z ∈ ball (0 : ℂ) 1, AnalyticAt ℂ F z ∧
        (fun t : ℂ => G (ν + t • e) x * a (ν + t • e)) =ᶠ[𝓝 z]
          fun t => p (ν + t • e) * F t := by
      intro z hz
      obtain ⟨g, hg, hΦg⟩ := hloc z hz
      have hPne : ∀ᶠ t in 𝓝[≠] z, p (ν + t • e) ≠ 0 :=
        ((hPan z hz).eventually_eq_zero_or_eventually_ne_zero).resolve_left (hPnot z hz)
      have h1 : F =ᶠ[𝓝[≠] z]
          fun t : ℂ => G (ν + t • e) x * a (ν + t • e) / p (ν + t • e) :=
        hmero.toMeromorphicNFOn_eq_self_on_nhdsNE hz
      have h2 : (fun t : ℂ => G (ν + t • e) x * a (ν + t • e) / p (ν + t • e)) =ᶠ[𝓝[≠] z] g := by
        filter_upwards [nhdsWithin_le_nhds hΦg, hPne] with t ht hpt
        rw [ht, mul_div_cancel_left₀ _ hpt]
      have hFg : F =ᶠ[𝓝 z] g :=
        ((meromorphicNFOn_toMeromorphicNFOn _ _ hz).eventuallyEq_nhdsNE_iff_eventuallyEq_nhds
          hg.meromorphicNFAt).mp (h1.trans h2)
      refine ⟨hg.congr hFg.symm, ?_⟩
      filter_upwards [hΦg, hFg] with t h3 h4
      rw [h3, h4]
    refine ⟨F, (hF 0 (mem_ball_self one_pos)).1, (hF 0 (mem_ball_self one_pos)).2, ?_⟩
    have hclosed : closedBall (0 : ℂ) ρ ⊆ ball 0 1 := closedBall_subset_ball hρ1
    have hdc : DiffContOnCl ℂ F (ball 0 |ρ|) := by
      refine DifferentiableOn.diffContOnCl fun z hz => ?_
      rw [abs_of_pos hρpos, closure_ball _ hρpos.ne'] at hz
      exact (hF z (hclosed hz)).1.differentiableAt.differentiableWithinAt
    rw [← hdc.circleAverage]
    refine Real.circleAverage_congr_sphere fun ζ hζ => ?_
    rw [abs_of_pos hρpos] at hζ
    have hζball : ζ ∈ ball (0 : ℂ) 1 := hclosed (sphere_subset_closedBall hζ)
    have := (hF ζ hζball).2.eq_of_nhds
    rw [this, mul_div_cancel_left₀ _ (hPsph ζ hζ)]
  refine ⟨ball ν₀ δ, ball_mem_nhds ν₀ hδpos, H, hHdiff, ?_, e, ?_⟩
  · intro ν hν x
    obtain ⟨F, -, hΦF, hHF⟩ := hval ν hν x
    have h0 := hΦF.eq_of_nhds
    simp only [zero_smul, add_zero] at h0
    rw [hHF, mul_comm (a ν), h0]
  · intro ν hν
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
    have hPa : AnalyticAt ℂ (fun t : ℂ => p (ν + t • e)) 0 := hPanν ν hν 0 h0
    have hAa : AnalyticAt ℂ (fun t : ℂ => a (ν + t • e)) 0 :=
      analyticAt_slice hW₁ ha (hballν ν hν 0 h0)
    obtain ⟨hlow, hkne⟩ := iteratedDeriv_eq_zero_of_lt_and_ne_zero hPa (hPnotν ν hν 0 h0)
    refine ⟨analyticOrderNatAt (fun t : ℂ => p (ν + t • e)) 0 + 1,
      fun i => ((analyticOrderNatAt (fun t : ℂ => p (ν + t • e)) 0).choose i : ℂ) *
        iteratedDeriv (analyticOrderNatAt (fun t : ℂ => p (ν + t • e)) 0 - i)
          (fun t : ℂ => a (ν + t • e)) 0 /
        iteratedDeriv (analyticOrderNatAt (fun t : ℂ => p (ν + t • e)) 0)
          (fun t : ℂ => p (ν + t • e)) 0, fun x => ?_⟩
    obtain ⟨F, hFa, hΦF, hHF⟩ := hval ν hν x
    have h1 := hΦF.iteratedDeriv_eq (analyticOrderNatAt (fun t : ℂ => p (ν + t • e)) 0)
    rw [iteratedDeriv_mul_eq_of_forall_lt hPa hFa hlow,
      iteratedDeriv_mul_eq_sum (analyticAt_slice hW₁ (hG x) (hballν ν hν 0 h0)) hAa] at h1
    rw [hHF, eq_div_of_mul_eq hkne ((mul_comm (F 0) _).trans h1.symm), Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [lineJet]
    ring

end Langlands.Analysis.Meromorphic
