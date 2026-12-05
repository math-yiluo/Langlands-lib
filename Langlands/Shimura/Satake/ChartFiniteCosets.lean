import Langlands.Shimura.Satake.ChartTriangular
import Langlands.Shimura.Satake.CartanSatake
import Langlands.Global.IntegralFiniteAdeles
import Mathlib.Topology.Algebra.Ring.Compact

/-! # Finiteness of the double cosets of the chart level

For an unramified chart `c` at a place `p` unramified in `K` and a cocharacter `μ`, the double
coset `K_p μ(p) K_p` is a finite union of left cosets of the level (`finite_doubleCosets`).

Proof: two points `k, k'` of the level whose matrix coordinates are congruent modulo `p^N`, for
`N` at least every difference `μ_w(i) - μ_w(j)`, satisfy `μ(p)⁻¹ k⁻¹ k' μ(p) ∈ K_p`
(`conj_mem_level`). So `k μ(p) K_p` depends only on the reduction of the coordinates of `k`
modulo the `N`-th power of the maximal ideal. These reductions take finitely many values,
because the completed integer rings are compact (`Langlands.Global.isCompact_adicCompletionIntegers`)
and so have finite quotients by powers of the maximal ideal.
-/

noncomputable section

open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Matrix
open scoped NumberField TensorProduct Valued WithZero

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

namespace Langlands.Shimura.KottwitzUnramified.Satake

open Langlands.Global.AdelicFunctoriality SatakeAlgebra

attribute [local instance] Fintype.ofFinite

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {p : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}

local notation "Places" => FinitePlacesAbove K p
local notation "ChartMatrices" => MatrixProduct K p n
local notation "Λc" => localCocharacters E K p n

section Matrix

/-- Conjugating a matrix close to the identity by a diagonal matrix keeps it integral. -/
theorem val_conj_le_one {F : Type*} [Field F] (v : Valuation F ℤᵐ⁰)
    {X X' Y : Matrix (Fin n) (Fin n) F} (hY : ∀ i j, v (Y i j) ≤ 1)
    (hX' : ∀ i j, v (X' i j) ≤ 1) (hYX : Y * X = 1) {N : ℕ}
    (hclose : ∀ i j, v (X' i j - X i j) ≤ WithZero.exp (-(N : ℤ)))
    {d dinv : Fin n → F} {μ : Fin n → ℤ} (hd : ∀ i, v (d i) = WithZero.exp (-μ i))
    (hdinv : ∀ i, dinv i * d i = 1) (hN : ∀ i j, μ i - μ j ≤ N) (i j : Fin n) :
    v ((Matrix.diagonal dinv * (Y * X') * Matrix.diagonal d) i j) ≤ 1 := by
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hij : i = j
  · subst hij
    rw [show dinv i * (Y * X') i i * d i = (Y * X') i i * (dinv i * d i) by ring, hdinv, mul_one,
      Matrix.mul_apply]
    apply v.map_sum_le
    intro l _
    rw [map_mul]
    exact mul_le_one' (hY _ _) (hX' _ _)
  · have hM : (Y * X') i j = (Y * (X' - X)) i j := by
      rw [Matrix.mul_sub, Matrix.sub_apply, hYX, Matrix.one_apply_ne hij, sub_zero]
    have hdinv' : v (dinv i) = WithZero.exp (μ i) := by
      have h := congrArg v (hdinv i)
      rw [map_mul, map_one, hd] at h
      calc v (dinv i) = v (dinv i) * (WithZero.exp (-μ i) * WithZero.exp (μ i)) := by
            rw [← WithZero.exp_add, neg_add_cancel, WithZero.exp_zero, mul_one]
        _ = v (dinv i) * WithZero.exp (-μ i) * WithZero.exp (μ i) := by rw [mul_assoc]
        _ = WithZero.exp (μ i) := by rw [h, one_mul]
    have hE : v ((Y * (X' - X)) i j) ≤ WithZero.exp (-(N : ℤ)) := by
      rw [Matrix.mul_apply]
      apply v.map_sum_le
      intro l _
      rw [map_mul, Matrix.sub_apply]
      exact (mul_le_of_le_one_left' (hY _ _)).trans (hclose l j)
    rw [hM, map_mul, map_mul, hdinv', hd j]
    calc WithZero.exp (μ i) * v ((Y * (X' - X)) i j) * WithZero.exp (-μ j)
        ≤ WithZero.exp (μ i) * WithZero.exp (-(N : ℤ)) * WithZero.exp (-μ j) :=
          mul_le_mul' (mul_le_mul' le_rfl hE) le_rfl
      _ = WithZero.exp (μ i + -(N : ℤ) + -μ j) := by rw [WithZero.exp_add, WithZero.exp_add]
      _ ≤ 1 := by
          rw [WithZero.exp_le_one_iff]
          have := hN i j
          omega

end Matrix

section Reduction

variable (K) in
/-- Elements of `𝔪^N` have valuation at most `exp(-N)`, as an ideal. -/
def valIdeal (w : Places) (N : ℕ) : Ideal (w.1.adicCompletionIntegers K) where
  carrier := {z | Valued.v (z : w.1.adicCompletion K) ≤ WithZero.exp (-(N : ℤ))}
  zero_mem' := by
    change Valued.v (0 : w.1.adicCompletion K) ≤ _
    rw [map_zero]
    exact zero_le
  add_mem' {a b} ha hb := by
    change Valued.v ((a : w.1.adicCompletion K) + b) ≤ _
    exact (Valuation.map_add _ _ _).trans (max_le ha hb)
  smul_mem' c z hz := by
    change Valued.v ((c : w.1.adicCompletion K) * z) ≤ _
    rw [map_mul]
    have hc : Valued.v (c : w.1.adicCompletion K) ≤ 1 := (mem_adicCompletionIntegers _ _ _).mp c.2
    exact (mul_le_of_le_one_left' hc).trans hz

theorem le_exp_neg_one_of_lt_one {x : ℤᵐ⁰} (hx : x < 1) : x ≤ WithZero.exp (-1 : ℤ) := by
  by_cases h0 : x = 0
  · rw [h0]
    exact zero_le
  · rw [← WithZero.exp_log h0] at hx ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hx
    rw [WithZero.exp_le_exp]
    omega

theorem maximalIdeal_le_valIdeal (w : Places) :
    IsLocalRing.maximalIdeal (w.1.adicCompletionIntegers K) ≤ valIdeal K w 1 := by
  intro z hz
  change Valued.v (z : w.1.adicCompletion K) ≤ WithZero.exp (-((1 : ℕ) : ℤ))
  have hz1 : Valued.v (z : w.1.adicCompletion K) ≤ 1 := (mem_adicCompletionIntegers _ _ _).mp z.2
  have hne : Valued.v (z : w.1.adicCompletion K) ≠ 1 := by
    intro h1
    apply (IsLocalRing.mem_maximalIdeal _).mp hz
    have hz0 : (z : w.1.adicCompletion K) ≠ 0 := by
      intro h
      rw [h, map_zero] at h1
      exact zero_ne_one h1
    have hinv : Valued.v ((z : w.1.adicCompletion K)⁻¹) ≤ 1 := by
      rw [map_inv₀, h1, inv_one]
    let z' : w.1.adicCompletionIntegers K := ⟨_, (mem_adicCompletionIntegers _ _ _).mpr hinv⟩
    have h1' : z * z' = 1 := by
      apply Subtype.ext
      change (z : w.1.adicCompletion K) * (z : w.1.adicCompletion K)⁻¹ = 1
      exact mul_inv_cancel₀ hz0
    exact ⟨⟨z, z', h1', by rw [mul_comm]; exact h1'⟩, rfl⟩
  simpa using le_exp_neg_one_of_lt_one (lt_of_le_of_ne hz1 hne)

theorem maximalIdeal_pow_le_valIdeal (w : Places) (N : ℕ) :
    IsLocalRing.maximalIdeal (w.1.adicCompletionIntegers K) ^ N ≤ valIdeal K w N := by
  induction N with
  | zero =>
    intro z _
    change Valued.v (z : w.1.adicCompletion K) ≤ WithZero.exp (-((0 : ℕ) : ℤ))
    simpa using (mem_adicCompletionIntegers _ _ _).mp z.2
  | succ N ih =>
    rw [pow_succ]
    apply Ideal.mul_le.mpr
    intro a ha b hb
    have h1 := ih ha
    have h2 := maximalIdeal_le_valIdeal w hb
    change Valued.v ((a : w.1.adicCompletion K) * b) ≤ WithZero.exp (-((N + 1 : ℕ) : ℤ))
    change Valued.v (a : w.1.adicCompletion K) ≤ WithZero.exp (-(N : ℤ)) at h1
    change Valued.v (b : w.1.adicCompletion K) ≤ WithZero.exp (-((1 : ℕ) : ℤ)) at h2
    rw [map_mul]
    calc Valued.v (a : w.1.adicCompletion K) * Valued.v (b : w.1.adicCompletion K)
        ≤ WithZero.exp (-(N : ℤ)) * WithZero.exp (-((1 : ℕ) : ℤ)) := mul_le_mul' h1 h2
      _ = WithZero.exp (-((N + 1 : ℕ) : ℤ)) := by
          rw [← WithZero.exp_add]
          congr 1
          push_cast
          ring

private theorem finite_completionQuotient (w : Global.FinitePlace K) (N : ℕ) :
    Finite (w.adicCompletionIntegers K ⧸
      IsLocalRing.maximalIdeal (w.adicCompletionIntegers K) ^ N) := by
  let : CompactSpace (w.adicCompletionIntegers K) :=
    isCompact_iff_compactSpace.mp (Langlands.Global.isCompact_adicCompletionIntegers K w)
  exact IsLocalRing.isOpen_iff_finite_quotient.mp
    (IsLocalRing.isOpen_maximalIdeal_pow (w.adicCompletionIntegers K) N)

/-- A finite reduction of the completed integers whose fibers consist of elements
congruent modulo the maximal-ideal power. -/
theorem exists_finite_reduction (w : Places) (N : ℕ) :
    ∃ (R : Type v) (_ : Finite R) (red : w.1.adicCompletionIntegers K → R),
      ∀ x y, red x = red y →
        Valued.v ((x : w.1.adicCompletion K) - y) ≤ WithZero.exp (-(N : ℤ)) := by
  let I : Ideal (w.1.adicCompletionIntegers K) := IsLocalRing.maximalIdeal _ ^ N
  refine ⟨w.1.adicCompletionIntegers K ⧸ I, finite_completionQuotient w.1 N,
    Ideal.Quotient.mk I, fun x y hxy => ?_⟩
  have hmem : x - y ∈ I := Ideal.Quotient.eq.mp hxy
  have hval : x - y ∈ valIdeal K w N := maximalIdeal_pow_le_valIdeal w N hmem
  exact hval

end Reduction

variable (c : UnramifiedChart σ p n)

section Cosets

/-- Points of the level with coordinates congruent modulo `p^N` define the same coset in
`K_p μ(p) K_p / K_p`. -/
theorem conj_mem_level (hp : IsUnramifiedAt p K) {μ : Λc} {N : ℕ}
    (hN : ∀ w i j, μ.1.1 w i - μ.1.1 w j ≤ N) {k k' : LocalPoints σ p} (hk : k ∈ c.level)
    (hk' : k' ∈ c.level)
    (hclose : ∀ w (i j : Fin n), Valued.v ((pointUnit c.charts k' : ChartMatrices) w i j -
      (pointUnit c.charts k : ChartMatrices) w i j) ≤ WithZero.exp (-(N : ℤ))) :
    (c.cocharPoint μ : LocalPoints σ p)⁻¹ * (k⁻¹ * k') * (c.cocharPoint μ : LocalPoints σ p) ∈
      c.level := by
  obtain ⟨hkint, hkinv⟩ := (c.mem_level _).mp hk
  obtain ⟨hk'int, hk'inv⟩ := (c.mem_level _).mp hk'
  have hint : ∀ {x : ChartMatrices}, x ∈ integralMatrices K p n →
      ∀ w (i j : Fin n), Valued.v (x w i j) ≤ 1 := by
    intro x hx w i j
    have h := hx w i j
    rwa [mem_adicCompletionIntegers] at h
  have hd : ∀ w (i : Fin n), Valued.v (((primeUnit p w ^ μ.1.1 w i : (w.1.adicCompletion K)ˣ) :
      w.1.adicCompletion K)) = WithZero.exp (-μ.1.1 w i) :=
    fun w i => valued_primeUnit_zpow w (hp w) _
  have hdinv : ∀ w (i : Fin n), ((primeUnit p w ^ (-μ.1.1 w i) : (w.1.adicCompletion K)ˣ) :
      w.1.adicCompletion K) * ((primeUnit p w ^ μ.1.1 w i : (w.1.adicCompletion K)ˣ) :
        w.1.adicCompletion K) = 1 := by
    intro w i
    rw [← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one]
  have hmap : pointUnit c.charts ((c.cocharPoint μ : LocalPoints σ p)⁻¹ * (k⁻¹ * k') *
      (c.cocharPoint μ : LocalPoints σ p)) = (cocharMatrixUnit K p n μ.1.1)⁻¹ *
        ((pointUnit c.charts k)⁻¹ * pointUnit c.charts k') * cocharMatrixUnit K p n μ.1.1 := by
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, c.pointUnit_cocharPoint]
  have hcoord : ∀ {a b : LocalPoints σ p} (w : Places),
      (((cocharMatrixUnit K p n μ.1.1)⁻¹ * ((pointUnit c.charts a)⁻¹ * pointUnit c.charts b) *
        cocharMatrixUnit K p n μ.1.1 : ChartMatricesˣ) : ChartMatrices) w =
        Matrix.diagonal (fun i => ((primeUnit p w ^ (-μ.1.1 w i) : (w.1.adicCompletion K)ˣ) :
          w.1.adicCompletion K)) *
          ((((pointUnit c.charts a)⁻¹ : ChartMatricesˣ) : ChartMatrices) w *
            (pointUnit c.charts b : ChartMatrices) w) *
          Matrix.diagonal (fun i => ((primeUnit p w ^ μ.1.1 w i : (w.1.adicCompletion K)ˣ) :
            w.1.adicCompletion K)) := by
    intro a b w
    rw [Units.val_mul, Units.val_mul, Units.val_mul, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply,
      cocharMatrixUnit_val]
    rfl
  rw [UnramifiedChart.mem_level, hmap]
  constructor
  · intro w i j
    rw [mem_adicCompletionIntegers, hcoord w]
    exact val_conj_le_one Valued.v (X := (pointUnit c.charts k : ChartMatrices) w)
      (hint hkinv w) (hint hk'int w) (congrFun (pointUnit c.charts k).inv_mul w) (hclose w)
      (hd w) (hdinv w) (hN w) i j
  · intro w i j
    rw [mem_adicCompletionIntegers]
    have hinv : ((cocharMatrixUnit K p n μ.1.1)⁻¹ * ((pointUnit c.charts k)⁻¹ *
        pointUnit c.charts k') * cocharMatrixUnit K p n μ.1.1)⁻¹ =
          (cocharMatrixUnit K p n μ.1.1)⁻¹ * ((pointUnit c.charts k')⁻¹ * pointUnit c.charts k) *
            cocharMatrixUnit K p n μ.1.1 := by
      group
    rw [hinv, hcoord w]
    have hclose' : ∀ (i j : Fin n), Valued.v ((pointUnit c.charts k : ChartMatrices) w i j -
        (pointUnit c.charts k' : ChartMatrices) w i j) ≤ WithZero.exp (-(N : ℤ)) := by
      intro i j
      rw [Valuation.map_sub_swap]
      exact hclose w i j
    exact val_conj_le_one Valued.v (X := (pointUnit c.charts k' : ChartMatrices) w)
      (hint hk'inv w) (hint hkint w) (congrFun (pointUnit c.charts k').inv_mul w) hclose'
      (hd w) (hdinv w) (hN w) i j

/-- **The double coset `K_p μ(p) K_p` is a finite union of left cosets of `K_p`.** -/
theorem finite_doubleCosets (hp : IsUnramifiedAt p K) (μ : Λc) :
    (doubleCosets c.level (c.cocharPoint μ : LocalPoints σ p)).Finite := by
  classical
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ w i j, μ.1.1 w i - μ.1.1 w j ≤ N := by
    refine ⟨∑ w : Places, ∑ i : Fin n, ∑ j : Fin n, (μ.1.1 w i - μ.1.1 w j).toNat,
      fun w i j => ?_⟩
    have h1 : μ.1.1 w i - μ.1.1 w j ≤ ((μ.1.1 w i - μ.1.1 w j).toNat : ℤ) := Int.self_le_toNat _
    have h2 : (μ.1.1 w i - μ.1.1 w j).toNat ≤
        ∑ w : Places, ∑ i : Fin n, ∑ j : Fin n, (μ.1.1 w i - μ.1.1 w j).toNat := by
      calc (μ.1.1 w i - μ.1.1 w j).toNat ≤ ∑ j : Fin n, (μ.1.1 w i - μ.1.1 w j).toNat :=
            Finset.single_le_sum (f := fun j => (μ.1.1 w i - μ.1.1 w j).toNat)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
        _ ≤ ∑ i : Fin n, ∑ j : Fin n, (μ.1.1 w i - μ.1.1 w j).toNat :=
            Finset.single_le_sum (f := fun i => ∑ j : Fin n, (μ.1.1 w i - μ.1.1 w j).toNat)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        _ ≤ _ := Finset.single_le_sum
              (f := fun w => ∑ i : Fin n, ∑ j : Fin n, (μ.1.1 w i - μ.1.1 w j).toNat)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ w)
    have h3 : ((μ.1.1 w i - μ.1.1 w j).toNat : ℤ) ≤
        ((∑ w : Places, ∑ i : Fin n, ∑ j : Fin n, (μ.1.1 w i - μ.1.1 w j).toNat : ℕ) : ℤ) := by
      exact_mod_cast h2
    linarith
  choose R hR red hred using fun w : Places => exists_finite_reduction (K := K) w N
  have hRf : ∀ w, Finite (R w) := hR
  let redK : c.level → (∀ w : Places, Fin n → Fin n → R w) := fun k w i j =>
    red w ⟨(pointUnit c.charts (k : LocalPoints σ p) : ChartMatrices) w i j,
      ((c.mem_level _).mp k.2).1 w i j⟩
  let φ : (∀ w : Places, Fin n → Fin n → R w) → LocalPoints σ p ⧸ c.level := fun r =>
    if h : ∃ k : c.level, redK k = r then
      (((h.choose : LocalPoints σ p) * (c.cocharPoint μ : LocalPoints σ p) : LocalPoints σ p) :
        LocalPoints σ p ⧸ c.level)
    else ((1 : LocalPoints σ p) : LocalPoints σ p ⧸ c.level)
  refine (Set.finite_range φ).subset ?_
  rintro q ⟨k, rfl⟩
  refine ⟨redK k, ?_⟩
  have h : ∃ k' : c.level, redK k' = redK k := ⟨k, rfl⟩
  have hφ : φ (redK k) = (((h.choose : LocalPoints σ p) * (c.cocharPoint μ : LocalPoints σ p) :
      LocalPoints σ p) : LocalPoints σ p ⧸ c.level) := dite_eq_left h
  rw [hφ]
  have hk' : redK h.choose = redK k := h.choose_spec
  rw [QuotientGroup.eq]
  have hclose : ∀ w (i j : Fin n),
      Valued.v ((pointUnit c.charts (k : LocalPoints σ p) : ChartMatrices) w i j -
        (pointUnit c.charts (h.choose : LocalPoints σ p) : ChartMatrices) w i j) ≤
          WithZero.exp (-(N : ℤ)) := by
    intro w i j
    exact hred w ⟨(pointUnit c.charts (k : LocalPoints σ p) : ChartMatrices) w i j,
      ((c.mem_level _).mp k.2).1 w i j⟩
      ⟨(pointUnit c.charts (h.choose : LocalPoints σ p) : ChartMatrices) w i j,
        ((c.mem_level _).mp h.choose.2).1 w i j⟩
      (congrFun (congrFun (congrFun hk' w) i) j).symm
  have hmem := conj_mem_level c hp hN h.choose.2 k.2 hclose
  have e : ((h.choose : LocalPoints σ p) * (c.cocharPoint μ : LocalPoints σ p))⁻¹ *
      ((k : LocalPoints σ p) * (c.cocharPoint μ : LocalPoints σ p)) =
        (c.cocharPoint μ : LocalPoints σ p)⁻¹ *
          ((h.choose : LocalPoints σ p)⁻¹ * (k : LocalPoints σ p)) *
            (c.cocharPoint μ : LocalPoints σ p) := by
    group
  rw [e]
  exact hmem

end Cosets

end Langlands.Shimura.KottwitzUnramified.Satake
