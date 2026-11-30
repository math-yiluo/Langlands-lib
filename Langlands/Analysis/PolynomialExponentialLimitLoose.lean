import Langlands.Analysis.PolynomialExponentialLimitStatement
import Langlands.Analysis.PolynomialExponentialLimitOneDim
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Module.Submodule.Union

/-! # Polynomial and polynomial exponential functions on a real vector space

Auxiliary results for Lapid's Lemma 1 (`Langlands.Analysis.PolynomialExponentialLimitStatement`).

* Polynomial functions `polynomialFunctions V M` (complex spans of products of at most `M` real
  linear forms): closure under products and translations, restriction to lines
  (`exists_line_poly`), decomposition into homogeneous components (`exists_homogeneous`), and
  vanishing from vanishing off finitely many hyperplanes (`eq_zero_of_generic`).
* The space `loose V` spanned by all functions `v ↦ P(v) e^{κ(v)}` with `P` polynomial and `κ`
  real-linear, without bounds on degrees or exponents: closure under products and linear
  pullbacks, finite presentations (`exists_repr`), restriction to lines as solutions of
  bidiagonal systems (`exists_line_sol_shape`, `exists_line_sol`), and uniqueness from an open
  set (`eq_zero_of_eqOn_open`). -/

noncomputable section

open Filter Topology Polynomial

set_option autoImplicit false

namespace Langlands.Analysis.PolyExpLimit

open Langlands.Global (polynomialFunctions polynomialFunctions_comp_linear)

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-! ### Polynomial functions -/

theorem pol_mono {M M' : ℕ} (h : M ≤ M') :
    polynomialFunctions V M ≤ polynomialFunctions V M' :=
  Submodule.span_mono fun _ ⟨k, hk, ℓ, hf⟩ => ⟨k, hk.trans h, ℓ, hf⟩

theorem prod_mem_pol {k : ℕ} (ℓ : Fin k → V →ₗ[ℝ] ℝ) :
    (fun v => ∏ j, ((ℓ j v : ℝ) : ℂ)) ∈ polynomialFunctions V k :=
  Submodule.subset_span ⟨k, le_rfl, ℓ, rfl⟩

theorem const_mem_pol (M : ℕ) (a : ℂ) : (fun _ : V => a) ∈ polynomialFunctions V M := by
  have h1 : (fun v : V => ∏ j : Fin 0, ((Fin.elim0 j : V →ₗ[ℝ] ℝ) v : ℂ)) ∈
      polynomialFunctions V M :=
    Submodule.subset_span ⟨0, Nat.zero_le _, Fin.elim0, rfl⟩
  have := (polynomialFunctions V M).smul_mem a h1
  convert this using 1
  funext v
  simp

theorem form_mem_pol (ℓ : V →ₗ[ℝ] ℝ) : (fun v => ((ℓ v : ℝ) : ℂ)) ∈ polynomialFunctions V 1 := by
  convert prod_mem_pol (fun _ : Fin 1 => ℓ) using 1
  funext v
  simp

/-- Products of polynomial functions of degrees at most `a` and `b` have degree at most
`a + b`. -/
theorem mul_mem_pol {a b : ℕ} {P Q : V → ℂ} (hP : P ∈ polynomialFunctions V a)
    (hQ : Q ∈ polynomialFunctions V b) : P * Q ∈ polynomialFunctions V (a + b) := by
  have hle : polynomialFunctions V a * polynomialFunctions V b ≤
      polynomialFunctions V (a + b) := by
    show Submodule.span ℂ _ * Submodule.span ℂ _ ≤ Submodule.span ℂ _
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨k, hk, ℓ, rfl⟩, _, ⟨k', hk', ℓ', rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨k + k', add_le_add hk hk', Fin.append ℓ ℓ', ?_⟩
    funext v
    simp only [Pi.mul_apply]
    rw [Fin.prod_univ_add]
    simp only [Fin.append_left, Fin.append_right]
  exact hle (Submodule.mul_mem_mul hP hQ)

theorem prod_affine_mem_pol {k : ℕ} (ℓ : Fin k → V →ₗ[ℝ] ℝ) (c : Fin k → ℂ) :
    (fun v => ∏ j, (((ℓ j v : ℝ) : ℂ) + c j)) ∈ polynomialFunctions V k := by
  induction k with
  | zero =>
    convert const_mem_pol (V := V) 0 1 using 1
    funext v
    simp
  | succ k ih =>
    have h1 := (polynomialFunctions V 1).add_mem (form_mem_pol (ℓ 0)) (const_mem_pol 1 (c 0))
    have := mul_mem_pol h1 (ih (fun j => ℓ j.succ) (fun j => c j.succ))
    rw [add_comm 1 k] at this
    convert this using 1
    funext v
    simp only [Pi.mul_apply, Pi.add_apply, Fin.prod_univ_succ]

/-- Translates of polynomial functions are polynomial functions of the same degree. -/
theorem pol_translate {M : ℕ} {P : V → ℂ} (hP : P ∈ polynomialFunctions V M) (a : V) :
    (fun v => P (v + a)) ∈ polynomialFunctions V M := by
  let tr : (V → ℂ) →ₗ[ℂ] (V → ℂ) := LinearMap.funLeft ℂ ℂ (fun v => v + a)
  apply (show polynomialFunctions V M ≤ (polynomialFunctions V M).comap tr from ?_) hP
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨k, hk, ℓ, rfl⟩
  simp only [SetLike.mem_coe, Submodule.mem_comap]
  convert pol_mono hk (prod_affine_mem_pol ℓ (fun j => ((ℓ j a : ℝ) : ℂ))) using 1
  funext v
  simp [tr, LinearMap.funLeft_apply, map_add, Complex.ofReal_add]

/-- **Restriction to lines.** A polynomial function of degree at most `M` is, on each line
`t ↦ x + t w`, a complex polynomial in `t` of degree at most `M`. -/
theorem exists_line_poly {M : ℕ} {P : V → ℂ} (hP : P ∈ polynomialFunctions V M) (x w : V) :
    ∃ q : ℂ[X], q.natDegree ≤ M ∧ ∀ t : ℝ, P (x + t • w) = q.eval (t : ℂ) := by
  induction hP using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, hk, ℓ, rfl⟩ := hf
    refine ⟨∏ j, (C ((ℓ j w : ℝ) : ℂ) * X + C ((ℓ j x : ℝ) : ℂ)), ?_, fun t => ?_⟩
    · refine (natDegree_prod_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => natDegree_linear_le).trans ?_
      simpa using hk
    · rw [eval_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [eval_add, eval_mul, eval_C, eval_X, map_add, map_smul, smul_eq_mul,
        Complex.ofReal_add, Complex.ofReal_mul]
      ring
  | zero => exact ⟨0, by simp, fun t => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨p, hp, hpe⟩ := hf
    obtain ⟨q, hq, hqe⟩ := hg
    exact ⟨p + q, (natDegree_add_le _ _).trans (max_le hp hq), fun t => by simp [hpe, hqe]⟩
  | smul a f _ hf =>
    obtain ⟨p, hp, hpe⟩ := hf
    exact ⟨C a * p, (natDegree_C_mul_le _ _).trans hp, fun t => by simp [hpe]⟩

/-- Homogeneous polynomial functions of degree `r`: the complex span of products of exactly `r`
real linear forms. -/
def homPol (V : Type*) [AddCommGroup V] [Module ℝ V] (r : ℕ) : Submodule ℂ (V → ℂ) :=
  Submodule.span ℂ {f | ∃ ℓ : Fin r → V →ₗ[ℝ] ℝ, f = fun v => ∏ j, ((ℓ j v : ℝ) : ℂ)}

theorem homPol_le_pol (r : ℕ) : homPol V r ≤ polynomialFunctions V r :=
  Submodule.span_mono fun _ ⟨ℓ, hf⟩ => ⟨r, le_rfl, ℓ, hf⟩

theorem homPol_smul {r : ℕ} {H : V → ℂ} (hH : H ∈ homPol V r) (t : ℝ) (w : V) :
    H (t • w) = (t : ℂ) ^ r * H w := by
  induction hH using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨ℓ, rfl⟩ := hf
    simp only [map_smul, smul_eq_mul, Complex.ofReal_mul, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  | zero => simp
  | add f g _ _ hf hg => simp only [Pi.add_apply, hf, hg]; ring
  | smul a f _ hf => simp only [Pi.smul_apply, smul_eq_mul, hf]; ring

/-- **Homogeneous components.** A polynomial function of degree at most `M` is a sum of
homogeneous polynomial functions of degrees `0, …, M`. -/
theorem exists_homogeneous {M : ℕ} {P : V → ℂ} (hP : P ∈ polynomialFunctions V M) :
    ∃ H : ℕ → V → ℂ, (∀ r, H r ∈ homPol V r) ∧
      ∀ v, P v = ∑ r ∈ Finset.range (M + 1), H r v := by
  classical
  induction hP using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨k, hk, ℓ, rfl⟩ := hf
    refine ⟨fun r => if r = k then (fun v => ∏ j, ((ℓ j v : ℝ) : ℂ)) else 0,
      fun r => ?_, fun v => ?_⟩
    · dsimp only
      split_ifs with h
      · subst h
        exact Submodule.subset_span ⟨ℓ, rfl⟩
      · exact zero_mem _
    · rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hr
        simp [hr]
      · intro hk'
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) hk'
  | zero => exact ⟨fun _ => 0, fun _ => zero_mem _, fun v => by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨H₁, hH₁, hf₁⟩ := hf
    obtain ⟨H₂, hH₂, hg₂⟩ := hg
    exact ⟨fun r => H₁ r + H₂ r, fun r => add_mem (hH₁ r) (hH₂ r),
      fun v => by simp [hf₁, hg₂, Finset.sum_add_distrib]⟩
  | smul a f _ hf =>
    obtain ⟨H, hH, hfH⟩ := hf
    exact ⟨fun r => a • H r, fun r => Submodule.smul_mem _ a (hH r),
      fun v => by simp [hfH, Finset.mul_sum]⟩

/-- **Separating vectors.** For a finite set `F` of real-linear maps `V → ℂ` there is a vector
on which the members of `F` take pairwise distinct values. -/
theorem exists_separating (F : Finset (V →ₗ[ℝ] ℂ)) :
    ∃ w : V, ∀ κ ∈ F, ∀ κ' ∈ F, κ w = κ' w → κ = κ' := by
  classical
  let S := (F ×ˢ F).filter fun p => p.1 ≠ p.2
  obtain ⟨w, hw⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (K := ℝ)
    (fun p : S => LinearMap.ker (p.1.1 - p.1.2)) (fun p htop => by
      apply (Finset.mem_filter.mp p.2).2
      ext v
      have hv : v ∈ LinearMap.ker (p.1.1 - p.1.2) := htop ▸ Submodule.mem_top
      simpa [sub_eq_zero] using hv)
  refine ⟨w, fun κ hκ κ' hκ' h => by_contra fun hne => hw
    ⟨(κ, κ'), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hκ, hκ'⟩, hne⟩⟩ ?_⟩
  simp [LinearMap.mem_ker, h]

/-- **Vanishing from generic vectors.** A polynomial function that vanishes at every vector on
which the members of a finite set `F` take pairwise distinct values vanishes identically. -/
theorem eq_zero_of_generic {M : ℕ} {H : V → ℂ} (hH : H ∈ polynomialFunctions V M)
    (F : Finset (V →ₗ[ℝ] ℂ))
    (h : ∀ w, (∀ κ ∈ F, ∀ κ' ∈ F, κ w = κ' w → κ = κ') → H w = 0) : ∀ w, H w = 0 := by
  classical
  obtain ⟨w₁, hw₁⟩ := exists_separating F
  intro w₀
  obtain ⟨q, -, hq⟩ := exists_line_poly hH w₀ w₁
  let bad : Finset ℂ := (F ×ˢ F).image fun p => -((p.1 - p.2) w₀) / ((p.1 - p.2) w₁)
  have hgood : ∀ s : ℝ, (s : ℂ) ∉ bad → q.eval (s : ℂ) = 0 := by
    intro s hs
    rw [← hq]
    refine h _ fun κ hκ κ' hκ' he => by_contra fun hne => hs ?_
    refine Finset.mem_image.mpr ⟨(κ, κ'), Finset.mem_product.mpr ⟨hκ, hκ'⟩, ?_⟩
    have h1 : (κ - κ') w₁ ≠ 0 := by
      rw [LinearMap.sub_apply, sub_ne_zero]
      exact fun h' => hne (hw₁ κ hκ κ' hκ' h')
    have h2 : (κ - κ') w₀ + s * (κ - κ') w₁ = 0 := by
      simp only [map_add, map_smul, Complex.real_smul] at he
      simp only [LinearMap.sub_apply]
      linear_combination he
    rw [div_eq_iff h1]
    linear_combination -h2
  have hq0 : q = 0 := by
    apply eq_zero_of_infinite_isRoot
    have hset : {s : ℝ | (s : ℂ) ∉ bad} =
        Set.univ \ ((fun s : ℝ => (s : ℂ)) ⁻¹' (bad : Set ℂ)) := by
      ext s
      simp
    have hinf : Set.Infinite ((fun s : ℝ => (s : ℂ)) '' {s : ℝ | (s : ℂ) ∉ bad}) := by
      refine Set.Infinite.image Complex.ofReal_injective.injOn ?_
      rw [hset]
      exact Set.infinite_univ.sdiff (bad.finite_toSet.preimage Complex.ofReal_injective.injOn)
    refine hinf.mono ?_
    rintro _ ⟨s, hs, rfl⟩
    exact hgood s hs
  have := hq 0
  rw [zero_smul, add_zero] at this
  rw [this, hq0, eval_zero]

/-! ### The loose class -/

/-- The complex span of all functions `v ↦ P(v) e^{κ(v)}` with `P` a polynomial function of some
degree and `κ` a real-linear map `V → ℂ`. -/
def loose (V : Type*) [AddCommGroup V] [Module ℝ V] : Submodule ℂ (V → ℂ) :=
  Submodule.span ℂ {f | ∃ (M : ℕ) (P : V → ℂ) (_ : P ∈ polynomialFunctions V M)
    (κ : V →ₗ[ℝ] ℂ), f = fun v => P v * Complex.exp (κ v)}

theorem pol_mul_exp_mem_loose {M : ℕ} {P : V → ℂ} (hP : P ∈ polynomialFunctions V M)
    (κ : V →ₗ[ℝ] ℂ) : (fun v => P v * Complex.exp (κ v)) ∈ loose V :=
  Submodule.subset_span ⟨M, P, hP, κ, rfl⟩

theorem pol_mem_loose {M : ℕ} {P : V → ℂ} (hP : P ∈ polynomialFunctions V M) : P ∈ loose V := by
  convert pol_mul_exp_mem_loose hP 0 using 1
  funext v
  simp

theorem const_mem_loose (a : ℂ) : (fun _ : V => a) ∈ loose V :=
  pol_mem_loose (const_mem_pol 0 a)

theorem mul_mem_loose {f g : V → ℂ} (hf : f ∈ loose V) (hg : g ∈ loose V) :
    f * g ∈ loose V := by
  have hle : loose V * loose V ≤ loose V := by
    show Submodule.span ℂ _ * Submodule.span ℂ _ ≤ Submodule.span ℂ _
    rw [Submodule.span_mul_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨M, P, hP, κ, rfl⟩, _, ⟨M', P', hP', κ', rfl⟩, rfl⟩
    refine Submodule.subset_span ⟨M + M', P * P', mul_mem_pol hP hP', κ + κ', ?_⟩
    funext v
    simp only [Pi.mul_apply, LinearMap.add_apply, Complex.exp_add]
    ring
  exact hle (Submodule.mul_mem_mul hf hg)

theorem comp_linear_mem_loose {W : Type*} [AddCommGroup W] [Module ℝ W] {f : V → ℂ}
    (hf : f ∈ loose V) (L : W →ₗ[ℝ] V) : f ∘ L ∈ loose W := by
  let pull : (V → ℂ) →ₗ[ℂ] (W → ℂ) := LinearMap.funLeft ℂ ℂ L
  apply (show loose V ≤ (loose W).comap pull from ?_) hf
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨M, P, hP, κ, rfl⟩
  exact Submodule.subset_span ⟨M, P ∘ L, polynomialFunctions_comp_linear L hP, κ.comp L, rfl⟩

theorem mem_loose_of_isPolyExpWithin {A : Set (V →ₗ[ℝ] ℂ)} {l : ℕ} {f : V → ℂ}
    (hf : IsPolyExpWithin A l f) : f ∈ loose V := by
  obtain ⟨m, lam, d, P, -, hP, -, hfv⟩ := hf
  have : f = ∑ k, fun v => P k v * Complex.exp (lam k v) := by
    funext v
    simp [hfv, Finset.sum_apply]
  rw [this]
  exact Submodule.sum_mem _ fun k _ => pol_mul_exp_mem_loose (hP k) (lam k)

/-- The monomial exponentials of one real variable are loose. -/
theorem mono_mem_loose (r : ℕ → ℂ) (j : ℕ) : mono r j ∈ loose ℝ := by
  have hP : (fun t : ℝ => (t : ℂ) ^ ((Finset.range j).filter fun i => r i = r j).card) ∈
      polynomialFunctions ℝ ((Finset.range j).filter fun i => r i = r j).card := by
    convert prod_mem_pol (V := ℝ)
      (fun _ : Fin ((Finset.range j).filter fun i => r i = r j).card => LinearMap.id) using 1
    funext t
    simp
  convert pol_mul_exp_mem_loose hP (LinearMap.toSpanSingleton ℝ ℂ (r j)) using 1
  funext t
  simp only [mono, LinearMap.toSpanSingleton_apply, Complex.real_smul, mul_comm (t : ℂ) (r j)]

/-- Solutions of the bidiagonal systems are loose functions of one real variable. -/
theorem sol_mem_loose (N : ℕ) (r : ℕ → ℂ) (Y : Fin N → ℂ) : (fun t => sol N r Y t) ∈ loose ℝ := by
  obtain ⟨b, hb⟩ := sol_eq_sum_mono N r Y
  have : (fun t => sol N r Y t) = ∑ j : Fin N, b j • mono r j := by
    funext t
    simp [hb, Finset.sum_apply]
  rw [this]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (mono_mem_loose r j)

/-- A finite presentation `f = ∑ᵢ Rᵢ e^{κᵢ}` of a loose function, with one degree bound. -/
theorem exists_fin_repr {f : V → ℂ} (hf : f ∈ loose V) :
    ∃ (n M : ℕ) (κ : Fin n → V →ₗ[ℝ] ℂ) (R : Fin n → V → ℂ),
      (∀ i, R i ∈ polynomialFunctions V M) ∧ ∀ v, f v = ∑ i, R i v * Complex.exp (κ i v) := by
  obtain ⟨n, a, g, hfg⟩ := Submodule.mem_span_set'.mp hf
  have hg := fun i => (g i).2
  simp only [Set.mem_ofPred_eq] at hg
  choose M P hP κ hgv using hg
  refine ⟨n, ∑ i, M i, κ, fun i => a i • P i, fun i => ?_, fun v => ?_⟩
  · exact Submodule.smul_mem _ _
      (pol_mono (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)) (hP i))
  · rw [← hfg]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hgv]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

/-- A presentation `f = ∑_{κ ∈ K} R_κ e^{κ}` of a loose function by a finite set `K` of
distinct exponents, with one degree bound. -/
theorem exists_repr {f : V → ℂ} (hf : f ∈ loose V) :
    ∃ (K : Finset (V →ₗ[ℝ] ℂ)) (M : ℕ) (R : (V →ₗ[ℝ] ℂ) → V → ℂ),
      (∀ κ, R κ ∈ polynomialFunctions V M) ∧
        ∀ v, f v = ∑ κ ∈ K, R κ v * Complex.exp (κ v) := by
  classical
  obtain ⟨n, M, κ, R, hR, hfv⟩ := exists_fin_repr hf
  refine ⟨Finset.univ.image κ, M, fun c => ∑ i ∈ Finset.univ.filter (fun i => κ i = c), R i,
    fun c => Submodule.sum_mem _ fun i _ => hR i, fun v => ?_⟩
  rw [hfv v, ← Finset.sum_fiberwise_of_maps_to (g := κ) (t := Finset.univ.image κ)
    (fun i _ => Finset.mem_image_of_mem κ (Finset.mem_univ i))]
  refine Finset.sum_congr rfl fun c _ => ?_
  dsimp only
  rw [Finset.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2]

/-- Conversely, a presentation over a finite set of exponents in `A` with degree bounds `D`
shows membership in `PE_{≤ l}(A)`. -/
theorem isPolyExpWithin_of_finset {A : Set (V →ₗ[ℝ] ℂ)} {l : ℕ} {f : V → ℂ}
    (K : Finset (V →ₗ[ℝ] ℂ)) (D : (V →ₗ[ℝ] ℂ) → ℕ) (R : (V →ₗ[ℝ] ℂ) → V → ℂ)
    (hK : ∀ κ ∈ K, κ ∈ A) (hR : ∀ κ ∈ K, R κ ∈ polynomialFunctions V (D κ))
    (hD : ∑ κ ∈ K, (D κ + 1) ≤ l) (hf : ∀ v, f v = ∑ κ ∈ K, R κ v * Complex.exp (κ v)) :
    IsPolyExpWithin A l f := by
  let e := K.equivFin
  refine ⟨K.card, fun k => (e.symm k).1, fun k => D (e.symm k).1, fun k => R (e.symm k).1,
    fun k => hK _ (e.symm k).2, fun k => hR _ (e.symm k).2, ?_, fun v => ?_⟩
  · calc ∑ k, (D (e.symm k).1 + 1) = ∑ κ : K, (D κ.1 + 1) :=
          Equiv.sum_comp e.symm (fun κ : K => D κ.1 + 1)
      _ = ∑ κ ∈ K, (D κ + 1) := Finset.sum_coe_sort K (fun κ => D κ + 1)
      _ ≤ l := hD
  · rw [hf v]
    exact ((Finset.sum_coe_sort K _).symm.trans
      (Equiv.sum_comp e.symm (fun κ : K => R κ.1 v * Complex.exp (κ.1 v))).symm)

/-! ### Restriction to lines -/

/-- **Lines and bidiagonal systems.** On the line `t ↦ x + t w`, a sum
`∑ₖ Pₖ e^{λₖ}` with `deg Pₖ ≤ dₖ` is `sol N r Y` for `N = ∑ₖ (dₖ + 1)`, the roots `r` of the shape
`d` with values `λₖ(w)`, and some `Y`. -/
theorem exists_line_sol_shape {m : ℕ} (d : Fin m → ℕ) (lam : Fin m → V →ₗ[ℝ] ℂ)
    (P : Fin m → V → ℂ) (hP : ∀ k, P k ∈ polynomialFunctions V (d k)) (x w : V) :
    ∃ Y : Fin (∑ k, (d k + 1)) → ℂ, ∀ t : ℝ,
      ∑ k, P k (x + t • w) * Complex.exp (lam k (x + t • w)) =
        sol (∑ k, (d k + 1)) (shapeRoots d fun k => lam k w) Y t := by
  choose p hpdeg hpev using fun k => exists_line_poly (hP k) x w
  obtain ⟨Y, hY⟩ := ev_eq_sol_shape d (fun k => lam k w)
    (fun k => C (Complex.exp (lam k x)) * p k) (fun k => (natDegree_C_mul_le _ _).trans (hpdeg k))
  refine ⟨Y, fun t => ?_⟩
  rw [← hY t]
  unfold ev
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hpev k t, map_add, map_smul, Complex.exp_add, eval_mul, eval_C, Complex.real_smul,
    mul_comm (t : ℂ) (lam k w)]
  ring

theorem exists_line_sol {f : V → ℂ} (hf : f ∈ loose V) (x w : V) :
    ∃ (N : ℕ) (r : ℕ → ℂ) (Y : Fin N → ℂ), ∀ t : ℝ, f (x + t • w) = sol N r Y t := by
  obtain ⟨n, M, κ, R, hR, hfv⟩ := exists_fin_repr hf
  obtain ⟨Y, hY⟩ := exists_line_sol_shape (fun _ => M) κ R hR x w
  exact ⟨_, _, Y, fun t => (hfv _).trans (hY t)⟩

/-- **Uniqueness.** On a real normed space, a loose function vanishing on a nonempty open set
vanishes identically. -/
theorem eq_zero_of_eqOn_open {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℂ}
    (hf : f ∈ loose E) {U : Set E} (hU : IsOpen U) (hne : U.Nonempty)
    (h0 : ∀ v ∈ U, f v = 0) (x : E) : f x = 0 := by
  obtain ⟨v, hv⟩ := hne
  obtain ⟨N, r, Y, hY⟩ := exists_line_sol hf v (x - v)
  have hcont : Continuous fun t : ℝ => v + t • (x - v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hY0 : Y = 0 := eq_zero_of_sol_eq_zero (hU.preimage hcont) ⟨0, by simpa using hv⟩
    fun t ht => (hY t).symm.trans (h0 _ ht)
  have h1 := hY 1
  rw [one_smul, add_sub_cancel] at h1
  rw [h1, hY0]
  simp [sol]

end Langlands.Analysis.PolyExpLimit
