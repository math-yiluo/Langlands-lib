import Langlands.Analysis.LocallyFiniteSymmetric
import Langlands.Representation.RealReductive.CasimirElement

/-!
# Factorial growth of words in a skew-adjoint family with a compact part

Let `E` be a complex inner product space and `D₀, …, D_{N-1}` skew-adjoint operators on `E`
whose commutators are real combinations `[D_k, D_a] = ∑_b A_{kba} D_b`. A weight
`w : Fin N → {0, 1}` singles out a "compact part" `{k | w k = 1}`, on which the structure
constants are antisymmetric and block diagonal, and on which `E` is locally finite. Put

* `Ω = -∑_k w_k D_k²` (the Casimir operator of the compact part),
* `C = ∑_a (1 - 2 w_a) D_a²` (the Casimir operator),

and assume that `C` is locally finite and commutes with every `D_a`. Then there is a constant
`R`, depending only on `A` and `w`, such that for every `v : E` there is `C_v` with
`‖D_{a₀} ⋯ D_{a_{n-1}} v‖ ≤ C_v Rⁿ n!` for all words (`Hyp.exists_bound`).

This extends the estimate behind Harish-Chandra's theorem that the vectors of an admissible
infinitesimally unitary `(𝔤, K)`-module are analytic (Wallach, *Real Reductive Groups I*,
Lemma 6.A.4.1, printed pp. 220–221, where `C` acts by a scalar and powers `Xⁿ` of one `X ∈ 𝔤`
are bounded) to arbitrary words and a locally finite `C`. The compact Casimir `Ω` controls the
growth of spectral support, and the commuting Casimir `C` gives a lower spectral bound on the
word orbit of each vector. The proof works with the spectral decomposition of `Ω` (which is
symmetric and locally finite): if every `Ω`-spectral component of `x` has eigenvalue `≤ s`, then every
spectral component of `D_a x` has eigenvalue `≤ (√s + c)²` (`Hyp.step`), where
`c² = ∑ w_k A_{kba}²`. This is proved with the operator `Ω̃ = -∑ w_k D̃_k²` on `E^N`, where
`D̃_k z = (D_k z_b + ∑_a A_{kba} z_a)_b`: the map `T z = ∑_a D_a z_a` satisfies
`T Ω̃ = Ω T`, and a Minkowski estimate gives `Re ∑_b ⟪(Ω̃ z)_b, z_b⟫ ≤ (√s + c)² ∑_b ‖z_b‖²`
when every `z_b` has spectrum `≤ s`. On the other hand `∑_a ‖D_a x‖² = 2 Re⟪Ω x, x⟫ - Re⟪C x, x⟫`.
-/

noncomputable section
set_option autoImplicit false

open scoped InnerProductSpace Nat ComplexConjugate

namespace Langlands.Analysis

namespace SkewFamilyGrowth

open LocallyFiniteSymmetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {N : ℕ}

section Defs

variable (D : Fin N → Module.End ℂ E) (A : Fin N → Fin N → Fin N → ℝ) (w : Fin N → ℝ)

/-- The Casimir operator of the compact part, `Ω = -∑_k w_k D_k²`. -/
def kOp : Module.End ℂ E :=
  -∑ a, (w a : ℂ) • (D a * D a)

/-- The Casimir operator `C = ∑_a (1 - 2 w_a) D_a²`. -/
def cOp : Module.End ℂ E :=
  ∑ a, ((1 - 2 * w a : ℝ) : ℂ) • (D a * D a)

/-- The word `D_{a₀} ⋯ D_{a_{n-1}}`. -/
def bword {n : ℕ} (a : Fin n → Fin N) : Module.End ℂ E :=
  (List.ofFn fun i => D (a i)).prod

/-- The growth constant `c = (∑_{k,b,a} w_k A_{kba}²)^{1/2}`. -/
def growth : ℝ :=
  √(∑ k, ∑ b, ∑ a, w k * A k b a ^ 2)

/-- `D̃_k z = (D_k z_b + ∑_a A_{kba} z_a)_b` on `Fin N → E`. -/
def tOp (k : Fin N) : Module.End ℂ (Fin N → E) :=
  LinearMap.pi fun b => D k ∘ₗ LinearMap.proj b + ∑ a, (A k b a : ℂ) • LinearMap.proj a

/-- `Ω̃ = -∑_k w_k D̃_k²` on `Fin N → E`. -/
def tilde : Module.End ℂ (Fin N → E) :=
  -∑ k, (w k : ℂ) • (tOp D A k * tOp D A k)

/-- `T z = ∑_a D_a z_a`. -/
def sumOp : (Fin N → E) →ₗ[ℂ] E :=
  ∑ a, D a ∘ₗ LinearMap.proj a

/-- The hypotheses: skew-adjointness, the commutation relations, the compact part, and local
finiteness. -/
structure Hyp : Prop where
  skew : ∀ a x y, ⟪D a x, y⟫_ℂ = -⟪x, D a y⟫_ℂ
  comm : ∀ k a, D k * D a - D a * D k = ∑ b, (A k b a : ℂ) • D b
  weight : ∀ k, w k = 0 ∨ w k = 1
  skewA : ∀ k, w k = 1 → ∀ a b, A k b a = -A k a b
  block : ∀ k, w k = 1 → ∀ a b, w a ≠ w b → A k b a = 0
  kfin : ∀ x, ∃ F : Submodule ℂ E, FiniteDimensional ℂ F ∧ x ∈ F ∧
    ∀ k, w k = 1 → ∀ y ∈ F, D k y ∈ F
  cfin : IsLocallyFinite (cOp D w)
  ccomm : ∀ a, D a * cOp D w = cOp D w * D a

end Defs

variable {D : Fin N → Module.End ℂ E} {A : Fin N → Fin N → Fin N → ℝ} {w : Fin N → ℝ}

theorem bword_zero (a : Fin 0 → Fin N) : bword D a = 1 := by
  simp [bword]

theorem bword_succ {n : ℕ} (a : Fin (n + 1) → Fin N) :
    bword D a = D (a 0) * bword D (fun i => a i.succ) := by
  simp [bword, List.ofFn_succ]

theorem growth_nonneg : 0 ≤ growth A w := Real.sqrt_nonneg _

theorem tOp_apply (k : Fin N) (z : Fin N → E) (b : Fin N) :
    tOp D A k z b = D k (z b) + ∑ a, (A k b a : ℂ) • z a := by
  simp [tOp]

theorem tilde_apply (z : Fin N → E) (b : Fin N) :
    tilde D A w z b = -∑ k, (w k : ℂ) • tOp D A k (tOp D A k z) b := by
  simp [tilde]

theorem sumOp_apply (z : Fin N → E) : sumOp D z = ∑ a, D a (z a) := by
  simp [sumOp]

theorem sumOp_single (a : Fin N) (x : E) : sumOp D (Pi.single a x) = D a x := by
  rw [sumOp_apply]
  have : ∀ b, D b ((Pi.single a x : Fin N → E) b) = if b = a then D a x else 0 := by
    intro b
    by_cases hb : b = a
    · subst hb; simp
    · simp [hb]
  simp only [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-! ### Elementary identities -/

namespace Hyp

variable (h : Hyp D A w)
include h

theorem weight_nonneg (k : Fin N) : 0 ≤ w k := by
  rcases h.weight k with h0 | h1 <;> simp [*]

theorem isSymmetric_sq (a : Fin N) : (D a * D a).IsSymmetric := fun x y => by
  rw [Module.End.mul_apply, Module.End.mul_apply, h.skew, h.skew a x (D a y), neg_neg]

theorem inner_sum_sq_apply (c : Fin N → ℝ) (x : E) :
    ⟪(∑ a, (c a : ℂ) • (D a * D a)) x, x⟫_ℂ = -∑ a, ((c a * ‖D a x‖ ^ 2 : ℝ) : ℂ) := by
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, sum_inner,
    inner_smul_left, Complex.conj_ofReal]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h.skew a (D a x) x, inner_self_eq_norm_sq_to_K]
  push_cast
  rw [mul_neg]
  rfl

theorem isSymmetric_sum_sq (c : Fin N → ℝ) : (∑ a, (c a : ℂ) • (D a * D a)).IsSymmetric := by
  intro x y
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [h.isSymmetric_sq a x y]

omit h in
theorem kOp_eq : kOp D w = ∑ a, ((-w a : ℝ) : ℂ) • (D a * D a) := by
  simp [kOp, Finset.sum_neg_distrib, neg_smul]

theorem isSymmetric_kOp : (kOp D w).IsSymmetric := by
  rw [kOp_eq]; exact h.isSymmetric_sum_sq _

theorem isSymmetric_cOp : (cOp D w).IsSymmetric := h.isSymmetric_sum_sq _

theorem re_inner_kOp (x : E) : RCLike.re ⟪kOp D w x, x⟫_ℂ = ∑ a, w a * ‖D a x‖ ^ 2 := by
  rw [kOp_eq, h.inner_sum_sq_apply]
  simp [-Complex.ofReal_pow]

theorem re_inner_cOp (x : E) :
    RCLike.re ⟪cOp D w x, x⟫_ℂ = -∑ a, (1 - 2 * w a) * ‖D a x‖ ^ 2 := by
  rw [cOp, h.inner_sum_sq_apply]
  simp [-Complex.ofReal_pow]

theorem sum_norm_sq_eq (x : E) :
    ∑ a, ‖D a x‖ ^ 2 = 2 * RCLike.re ⟪kOp D w x, x⟫_ℂ - RCLike.re ⟪cOp D w x, x⟫_ℂ := by
  rw [h.re_inner_kOp, h.re_inner_cOp, sub_neg_eq_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

/-- `Ω` commutes with the compact part. -/
theorem comm_kOp {k : Fin N} (hk : w k = 1) : D k * kOp D w = kOp D w * D k := by
  have hterm : ∀ i, D k * (D i * D i) - D i * D i * D k =
      (∑ j, (A k j i : ℂ) • D j) * D i + D i * (∑ j, (A k j i : ℂ) • D j) := by
    intro i
    rw [← h.comm k i]
    noncomm_ring
  have key : D k * kOp D w - kOp D w * D k =
      -∑ i, (w i : ℂ) • (D k * (D i * D i) - D i * D i * D k) := by
    simp only [kOp, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm,
      smul_mul_assoc, smul_sub, Finset.sum_sub_distrib]
    abel
  rw [← sub_eq_zero, key, neg_eq_zero]
  simp_rw [hterm]
  refine Langlands.RealReductive.sum_smul_symm_mul_eq_zero D (fun i => (w i : ℂ))
    (fun j i => (A k j i : ℂ)) fun i j => ?_
  by_cases hij : w i = w j
  · rw [hij, h.skewA k hk i j]
    push_cast
    ring
  · rw [h.block k hk i j hij, h.block k hk j i (Ne.symm hij)]
    simp

/-- `Ω` is symmetric and locally finite. -/
theorem isDiag_kOp : IsDiag (kOp D w) where
  symm := h.isSymmetric_kOp
  locallyFinite := fun x => by
    obtain ⟨F, hF, hx, hD⟩ := h.kfin x
    refine ⟨F, hF, hx, fun y hy => ?_⟩
    simp only [kOp, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply,
      Module.End.mul_apply]
    refine F.neg_mem (F.sum_mem fun a _ => ?_)
    rcases h.weight a with ha | ha
    · rw [ha]; simp
    · exact F.smul_mem _ (hD a ha _ (hD a ha y hy))

/-- `C` is symmetric and locally finite. -/
theorem isDiag_cOp : IsDiag (cOp D w) :=
  ⟨h.isSymmetric_cOp, h.cfin⟩

omit h in
/-- The vectors whose `Ω`-spectral components all have eigenvalue `≤ s`. -/
def below (h : Hyp D A w) (s : ℝ) : Submodule ℂ E where
  carrier := {x | ∀ μ, s < μ → proj h.isDiag_kOp μ x = 0}
  add_mem' := by
    intro x y hx hy μ hμ
    rw [map_add, hx μ hμ, hy μ hμ, add_zero]
  zero_mem' := by
    intro μ _
    exact map_zero _
  smul_mem' := by
    intro c x hx μ hμ
    rw [map_smul, hx μ hμ, smul_zero]

theorem mem_below {s : ℝ} {x : E} :
    x ∈ h.below s ↔ ∀ μ, s < μ → proj h.isDiag_kOp μ x = 0 := Iff.rfl

theorem re_inner_le_of_mem_below {s : ℝ} {x : E} (hx : x ∈ h.below s) :
    RCLike.re ⟪kOp D w x, x⟫_ℂ ≤ s * ‖x‖ ^ 2 :=
  re_inner_apply_le h.isDiag_kOp hx

theorem D_mem_below {k : Fin N} (hk : w k = 1) {s : ℝ} {x : E} (hx : x ∈ h.below s) :
    D k x ∈ h.below s := by
  intro μ hμ
  rw [proj_comm h.isDiag_kOp (S := D k) (fun y => LinearMap.congr_fun (h.comm_kOp hk) y) μ x,
    hx μ hμ, map_zero]

theorem proj_cOp_D {M : ℝ} {x : E} (hx : ∀ l, l < -M → proj h.isDiag_cOp l x = 0) (a : Fin N) :
    ∀ l, l < -M → proj h.isDiag_cOp l (D a x) = 0 := by
  intro l hl
  rw [proj_comm h.isDiag_cOp (S := D a) (fun y => LinearMap.congr_fun (h.ccomm a) y) l x,
    hx l hl, map_zero]

theorem norm_D_le {s M : ℝ} {x : E} (hx : x ∈ h.below s)
    (hxC : ∀ l, l < -M → proj h.isDiag_cOp l x = 0) (hsM : 0 ≤ 2 * s + M) (a : Fin N) :
    ‖D a x‖ ≤ √(2 * s + M) * ‖x‖ := by
  have h1 : ‖D a x‖ ^ 2 ≤ ∑ b, ‖D b x‖ ^ 2 :=
    Finset.single_le_sum (f := fun b => ‖D b x‖ ^ 2) (fun b _ => sq_nonneg _) (Finset.mem_univ a)
  have h2 := h.sum_norm_sq_eq x
  have h3 := h.re_inner_le_of_mem_below hx
  have h4 := le_re_inner_apply h.isDiag_cOp hxC
  have h5 : ‖D a x‖ ^ 2 ≤ (2 * s + M) * ‖x‖ ^ 2 := by nlinarith
  calc ‖D a x‖ = √(‖D a x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ √((2 * s + M) * ‖x‖ ^ 2) := Real.sqrt_le_sqrt h5
    _ = √(2 * s + M) * ‖x‖ := by rw [Real.sqrt_mul hsM, Real.sqrt_sq (norm_nonneg _)]

/-! ### The operator `Ω̃` on `E^N` -/

theorem sumOp_tOp (k : Fin N) (z : Fin N → E) : sumOp D (tOp D A k z) = D k (sumOp D z) := by
  have hc : ∀ a, D k (D a (z a)) = D a (D k (z a)) + ∑ b, (A k b a : ℂ) • D b (z a) := by
    intro a
    have := LinearMap.congr_fun (h.comm k a) (z a)
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.sum_apply,
      LinearMap.smul_apply] at this
    rw [← this]
    abel
  simp only [sumOp_apply, tOp_apply, map_add, map_sum, map_smul, Finset.sum_add_distrib, hc]
  congr 1
  exact Finset.sum_comm

theorem sumOp_tilde (z : Fin N → E) : sumOp D (tilde D A w z) = kOp D w (sumOp D z) := by
  simp only [tilde, kOp, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    Module.End.mul_apply, map_neg, map_sum, map_smul, h.sumOp_tOp]

omit h in
theorem tOp_mem {F : Submodule ℂ E} {k : Fin N} (hk : ∀ y ∈ F, D k y ∈ F) {z : Fin N → E}
    (hz : ∀ b, z b ∈ F) (b : Fin N) : tOp D A k z b ∈ F := by
  rw [tOp_apply]
  exact F.add_mem (hk _ (hz b)) (F.sum_mem fun a _ => F.smul_mem _ (hz a))

theorem tilde_mem {F : Submodule ℂ E} (hF : ∀ k, w k = 1 → ∀ y ∈ F, D k y ∈ F) {z : Fin N → E}
    (hz : ∀ b, z b ∈ F) (b : Fin N) : tilde D A w z b ∈ F := by
  rw [tilde_apply]
  refine F.neg_mem (F.sum_mem fun k _ => ?_)
  rcases h.weight k with hk | hk
  · rw [hk]; simp
  · exact F.smul_mem _ (tOp_mem (hF k hk) (tOp_mem (hF k hk) hz) b)

/-- `D̃_k` is skew-adjoint for the inner product `∑_b ⟪z_b, y_b⟫` when `w k = 1`. -/
theorem inner_tOp {k : Fin N} (hk : w k = 1) (z y : Fin N → E) :
    ∑ b, ⟪tOp D A k z b, y b⟫_ℂ = -∑ b, ⟪z b, tOp D A k y b⟫_ℂ := by
  simp only [tOp_apply, inner_add_left, inner_add_right, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, Complex.conj_ofReal, Finset.sum_add_distrib, neg_add]
  congr 1
  · rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun b _ => h.skew k (z b) (y b)
  · rw [Finset.sum_comm (f := fun b a => (A k b a : ℂ) * ⟪z b, y a⟫_ℂ), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [h.skewA k hk a b]
    push_cast
    ring

theorem re_sum_inner_tilde (z : Fin N → E) :
    RCLike.re (∑ b, ⟪tilde D A w z b, z b⟫_ℂ) = ∑ k, w k * ∑ b, ‖tOp D A k z b‖ ^ 2 := by
  have hk : ∀ k, ∑ b, ⟪(w k : ℂ) • tOp D A k (tOp D A k z) b, z b⟫_ℂ =
      -∑ b, ((w k * ‖tOp D A k z b‖ ^ 2 : ℝ) : ℂ) := by
    intro k
    rcases h.weight k with h0 | h1
    · simp [h0]
    · have := h.inner_tOp h1 (tOp D A k z) z
      simp only [h1, Complex.ofReal_one, one_smul, one_mul]
      rw [this]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [inner_self_eq_norm_sq_to_K]
      push_cast
      rfl
  have e : ∑ b, ⟪tilde D A w z b, z b⟫_ℂ =
      -∑ k, ∑ b, ⟪(w k : ℂ) • tOp D A k (tOp D A k z) b, z b⟫_ℂ := by
    simp only [tilde_apply, inner_neg_left, sum_inner, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
  rw [e]
  simp only [hk, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum]
  simp [-Complex.ofReal_pow]

/-! ### A Minkowski inequality -/

omit h [InnerProductSpace ℂ E] in
theorem sum_norm_add_sq_le {ι : Type*} (S : Finset ι) (c : ι → ℝ) (hc : ∀ i, 0 ≤ c i)
    (x y : ι → E) :
    ∑ i ∈ S, c i * ‖x i + y i‖ ^ 2 ≤
      (√(∑ i ∈ S, c i * ‖x i‖ ^ 2) + √(∑ i ∈ S, c i * ‖y i‖ ^ 2)) ^ 2 := by
  have hX : 0 ≤ ∑ i ∈ S, c i * ‖x i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)
  have hY : 0 ≤ ∑ i ∈ S, c i * ‖y i‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (sq_nonneg _)
  have hCS := Real.sum_mul_le_sqrt_mul_sqrt S (fun i => √(c i) * ‖x i‖) (fun i => √(c i) * ‖y i‖)
  have e1 : ∀ (u : ι → E) i, (√(c i) * ‖u i‖) ^ 2 = c i * ‖u i‖ ^ 2 := fun u i => by
    rw [mul_pow, Real.sq_sqrt (hc i)]
  have e3 : ∀ i, (√(c i) * ‖x i‖) * (√(c i) * ‖y i‖) = c i * (‖x i‖ * ‖y i‖) := fun i => by
    rw [mul_mul_mul_comm, Real.mul_self_sqrt (hc i)]
  simp only [e1, e3] at hCS
  calc ∑ i ∈ S, c i * ‖x i + y i‖ ^ 2 ≤ ∑ i ∈ S, c i * (‖x i‖ + ‖y i‖) ^ 2 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2) (hc i)
    _ = ∑ i ∈ S, c i * ‖x i‖ ^ 2 + 2 * ∑ i ∈ S, c i * (‖x i‖ * ‖y i‖) +
          ∑ i ∈ S, c i * ‖y i‖ ^ 2 := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
        rw [add_sq, Real.sq_sqrt hX, Real.sq_sqrt hY]
        nlinarith [hCS]

theorem growth_sq : growth A w ^ 2 = ∑ k, ∑ b, ∑ a, w k * A k b a ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => mul_nonneg (h.weight_nonneg k) (sq_nonneg _))

/-- **The quadratic estimate for `Ω̃`.** -/
theorem re_sum_inner_tilde_le {s : ℝ} (hs : 0 ≤ s) {z : Fin N → E} (hz : ∀ b, z b ∈ h.below s) :
    RCLike.re (∑ b, ⟪tilde D A w z b, z b⟫_ℂ) ≤ (√s + growth A w) ^ 2 * ∑ b, ‖z b‖ ^ 2 := by
  have hc : ∀ p : Fin N × Fin N, 0 ≤ w p.1 := fun p => h.weight_nonneg p.1
  set nz := ∑ b, ‖z b‖ ^ 2 with hnz_def
  have hnz : 0 ≤ nz := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hX : ∑ p : Fin N × Fin N, w p.1 * ‖D p.1 (z p.2)‖ ^ 2 ≤ s * nz := by
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_comm, hnz_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [← h.re_inner_kOp]
    exact h.re_inner_le_of_mem_below (hz b)
  have hY : ∑ p : Fin N × Fin N, w p.1 * ‖∑ a, (A p.1 p.2 a : ℂ) • z a‖ ^ 2 ≤
      growth A w ^ 2 * nz := by
    rw [h.growth_sq, Fintype.sum_prod_type, Finset.sum_mul]
    dsimp only
    refine Finset.sum_le_sum fun k _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    have h1 : ‖∑ a, (A k b a : ℂ) • z a‖ ≤ ∑ a, |A k b a| * ‖z a‖ := by
      refine (norm_sum_le _ _).trans (le_of_eq ?_)
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    have h2 : (∑ a, |A k b a| * ‖z a‖) ^ 2 ≤ (∑ a, |A k b a| ^ 2) * nz :=
      Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    simp only [sq_abs] at h2
    rw [← Finset.mul_sum]
    calc w k * ‖∑ a, (A k b a : ℂ) • z a‖ ^ 2 ≤ w k * ((∑ a, A k b a ^ 2) * nz) :=
          mul_le_mul_of_nonneg_left
            ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2) (h.weight_nonneg k)
      _ = _ := by ring
  have hg := growth_nonneg (A := A) (w := w)
  calc RCLike.re (∑ b, ⟪tilde D A w z b, z b⟫_ℂ) = ∑ k, w k * ∑ b, ‖tOp D A k z b‖ ^ 2 :=
        h.re_sum_inner_tilde z
    _ = ∑ p : Fin N × Fin N, w p.1 * ‖D p.1 (z p.2) + ∑ a, (A p.1 p.2 a : ℂ) • z a‖ ^ 2 := by
        rw [Fintype.sum_prod_type]
        simp only [Finset.mul_sum, tOp_apply]
    _ ≤ (√(∑ p : Fin N × Fin N, w p.1 * ‖D p.1 (z p.2)‖ ^ 2) +
          √(∑ p : Fin N × Fin N, w p.1 * ‖∑ a, (A p.1 p.2 a : ℂ) • z a‖ ^ 2)) ^ 2 :=
        sum_norm_add_sq_le _ _ hc _ _
    _ ≤ (√(s * nz) + √(growth A w ^ 2 * nz)) ^ 2 := by
        gcongr
    _ = (√s + growth A w) ^ 2 * nz := by
        rw [Real.sqrt_mul hs, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hg, ← add_mul, mul_pow,
          Real.sq_sqrt hnz]

/-! ### The spectral step -/

/-- **Spectral step.** If the `Ω`-spectrum of `x` lies in `(-∞, s]`, then that of `D_a x`
lies in `(-∞, (√s + c)²]`. -/
theorem step {s : ℝ} (hs : 0 ≤ s) {x : E} (hx : x ∈ h.below s) (a : Fin N) :
    D a x ∈ h.below ((√s + growth A w) ^ 2) := by
  intro μ hμ
  obtain ⟨F₀, hF₀, hxF₀, hD⟩ := h.kfin x
  set F := F₀ ⊓ h.below s with hF_def
  have : FiniteDimensional ℂ F := Submodule.finiteDimensional_of_le inf_le_left
  have hFst : ∀ k, w k = 1 → ∀ y ∈ F, D k y ∈ F :=
    fun k hk y hy => ⟨hD k hk y hy.1, h.D_mem_below hk hy.2⟩
  let ι : (Fin N → F) →ₗ[ℂ] (Fin N → E) := LinearMap.compLeft F.subtype (Fin N)
  have hι : ∀ y b, ι y b = (y b : E) := fun _ _ => rfl
  let Ψ : Module.End ℂ (Fin N → E) := tilde D A w - (μ : ℂ) • 1
  have hΨ : ∀ z b, Ψ z b = tilde D A w z b - (μ : ℂ) • z b := fun _ _ => rfl
  have hΨmem : ∀ y b, Ψ (ι y) b ∈ F := fun y b => by
    rw [hΨ]
    exact F.sub_mem (h.tilde_mem hFst (fun b => (y b).2) b) (F.smul_mem _ (y b).2)
  let Φ : (Fin N → F) →ₗ[ℂ] (Fin N → F) :=
    LinearMap.pi fun b => LinearMap.codRestrict F (LinearMap.proj b ∘ₗ Ψ ∘ₗ ι)
      (fun y => hΨmem y b)
  have hΦ : ∀ y, ι (Φ y) = Ψ (ι y) := fun y => rfl
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    set z := ι y with hz_def
    have hz0 : Ψ z = 0 := by rw [hz_def, ← hΦ, hy, map_zero]
    have heq : tilde D A w z = (μ : ℂ) • z := by
      funext b
      have := congrFun hz0 b
      rw [hΨ, Pi.zero_apply, sub_eq_zero] at this
      exact this
    have hzb : ∀ b, z b ∈ h.below s := fun b => (y b).2.2
    have h1 : RCLike.re (∑ b, ⟪tilde D A w z b, z b⟫_ℂ) = μ * ∑ b, ‖z b‖ ^ 2 := by
      rw [heq]
      simp only [Pi.smul_apply, inner_smul_left, Complex.conj_ofReal,
        inner_self_eq_norm_sq_to_K, ← Finset.mul_sum]
      simp [Finset.mul_sum, ← Complex.ofReal_pow]
    have h2 := h.re_sum_inner_tilde_le hs hzb
    have hnn : 0 ≤ ∑ b, ‖z b‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hnz : ∑ b, ‖z b‖ ^ 2 = 0 := by
      have : ∑ b, ‖z b‖ ^ 2 ≤ 0 := by nlinarith
      exact le_antisymm this hnn
    funext b
    have hb := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg ‖z b‖)).mp hnz b
      (Finset.mem_univ b)
    have : (y b : E) = 0 := by
      rw [← hι y b, ← hz_def]
      simpa using hb
    exact Subtype.ext this
  have hsurj : Function.Surjective Φ := LinearMap.injective_iff_surjective.mp hinj
  have hxF : x ∈ F := ⟨hxF₀, hx⟩
  obtain ⟨y, hy⟩ := hsurj (Pi.single a ⟨x, hxF⟩)
  have hιs : ι (Pi.single a ⟨x, hxF⟩) = Pi.single a x := by
    funext b
    rw [hι]
    by_cases hb : b = a
    · subst hb; simp
    · simp [hb]
  have hDa : D a x = sumOp D (Ψ (ι y)) := by
    rw [← hΦ, hy, hιs, sumOp_single]
  have hsum : sumOp D (Ψ (ι y)) = kOp D w (sumOp D (ι y)) - (μ : ℂ) • sumOp D (ι y) := by
    have : Ψ (ι y) = tilde D A w (ι y) - (μ : ℂ) • ι y := rfl
    rw [this, map_sub, map_smul, h.sumOp_tilde]
  rw [hDa, hsum, map_sub, map_smul,
    proj_comm h.isDiag_kOp (S := kOp D w) (fun _ => rfl) μ, apply_proj, sub_self]

/-! ### The factorial bound -/

theorem bound_aux {s₀ M : ℝ} (hs₀ : 0 ≤ s₀) (hM : 0 ≤ M) {v : E} (hv : v ∈ h.below s₀)
    (hvC : ∀ l, l < -M → proj h.isDiag_cOp l v = 0) :
    ∀ (n : ℕ) (a : Fin n → Fin N),
      bword D a v ∈ h.below ((√s₀ + n * growth A w) ^ 2) ∧
      (∀ l, l < -M → proj h.isDiag_cOp l (bword D a v) = 0) ∧
      ‖bword D a v‖ ≤ ‖v‖ * ∏ j ∈ Finset.range n, √(2 * (√s₀ + j * growth A w) ^ 2 + M) := by
  intro n
  induction n with
  | zero =>
    intro a
    simp only [bword_zero, Module.End.one_apply, CharP.cast_eq_zero, zero_mul, add_zero,
      Real.sq_sqrt hs₀, Finset.range_zero, Finset.prod_empty, mul_one, le_refl, and_true]
    exact ⟨hv, hvC⟩
  | succ n ih =>
    intro a
    obtain ⟨h1, h2, h3⟩ := ih (fun i => a i.succ)
    rw [bword_succ, Module.End.mul_apply]
    have hg := growth_nonneg (A := A) (w := w)
    have hsn : 0 ≤ √s₀ + n * growth A w := by positivity
    refine ⟨?_, h.proj_cOp_D h2 (a 0), ?_⟩
    · have := h.step (sq_nonneg (√s₀ + n * growth A w)) h1 (a 0)
      rw [Real.sqrt_sq hsn] at this
      convert this using 3
      push_cast
      ring
    · have hn := h.norm_D_le h1 h2 (by positivity) (a 0)
      rw [Finset.prod_range_succ]
      calc ‖D (a 0) (bword D (fun i => a i.succ) v)‖
          ≤ √(2 * (√s₀ + n * growth A w) ^ 2 + M) * ‖bword D (fun i => a i.succ) v‖ := hn
        _ ≤ √(2 * (√s₀ + n * growth A w) ^ 2 + M) *
              (‖v‖ * ∏ j ∈ Finset.range n, √(2 * (√s₀ + j * growth A w) ^ 2 + M)) :=
            mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
        _ = _ := by ring

omit h in
theorem prod_range_le (m n : ℕ) :
    ∏ j ∈ Finset.range n, ((m + j + 1 : ℕ) : ℝ) ≤ 2 ^ (m + n) * n ! := by
  have key : (∏ j ∈ Finset.range n, (m + j + 1)) * m ! = (m + n)! := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, mul_right_comm, ih, ← add_assoc, Nat.factorial_succ]
      ring
  have hc := Nat.add_choose_mul_factorial_mul_factorial m n
  have hP : ∏ j ∈ Finset.range n, (m + j + 1) = (m + n).choose n * n ! := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos m)
    rw [key, ← hc]
    ring
  have hle : ∏ j ∈ Finset.range n, (m + j + 1) ≤ 2 ^ (m + n) * n ! := by
    rw [hP]
    exact Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)
  exact_mod_cast hle

/-- **Factorial bound for words.** There is a constant `R` depending only on `A` and `w` such
that for every `v` there is `C` with `‖D_{a₀} ⋯ D_{a_{n-1}} v‖ ≤ C Rⁿ n!`. -/
theorem exists_bound (v : E) : ∃ C : ℝ, ∀ (n : ℕ) (a : Fin n → Fin N),
    ‖bword D a v‖ ≤ C * (2 * (√2 * growth A w + 1)) ^ n * n ! := by
  obtain ⟨S, hS, -⟩ := exists_finset_sum_proj h.isDiag_kOp v
  obtain ⟨S', hS', -⟩ := exists_finset_sum_proj h.isDiag_cOp v
  set s₀ := ∑ μ ∈ S, |μ| with hs₀_def
  set M := ∑ μ ∈ S', |μ| with hM_def
  have hs₀ : 0 ≤ s₀ := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hv : v ∈ h.below s₀ := by
    intro μ hμ
    refine hS μ fun hmem => ?_
    have : |μ| ≤ s₀ := Finset.single_le_sum (f := fun i => |i|) (fun i _ => abs_nonneg i) hmem
    linarith [le_abs_self μ]
  have hvC : ∀ l, l < -M → proj h.isDiag_cOp l v = 0 := by
    intro l hl
    refine hS' l fun hmem => ?_
    have : |l| ≤ M := Finset.single_le_sum (f := fun i => |i|) (fun i _ => abs_nonneg i) hmem
    linarith [neg_abs_le l]
  set g := growth A w with hg_def
  have hg : 0 ≤ g := growth_nonneg
  set α := √2 * √s₀ + √M with hα_def
  set m := ⌈α⌉₊ with hm_def
  refine ⟨‖v‖ * 2 ^ m, fun n a => ?_⟩
  obtain ⟨-, -, hb⟩ := h.bound_aux hs₀ hM hv hvC n a
  refine hb.trans ?_
  have hf : ∀ j : ℕ, √(2 * (√s₀ + j * g) ^ 2 + M) ≤ (√2 * g + 1) * ((m + j + 1 : ℕ) : ℝ) := by
    intro j
    have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hMq : (√M) ^ 2 = M := Real.sq_sqrt hM
    have hαm : α ≤ m := Nat.le_ceil α
    have hp : 0 ≤ √2 * (√s₀ + j * g) := by positivity
    have hq : 0 ≤ √M := Real.sqrt_nonneg _
    have hpq : √2 * (√s₀ + j * g) + √M ≤ (√2 * g + 1) * ((m + j + 1 : ℕ) : ℝ) := by
      have e : √2 * (√s₀ + j * g) + √M = α + √2 * g * j := by rw [hα_def]; ring
      rw [e]
      push_cast
      have h1 : 0 ≤ √2 * g := by positivity
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      nlinarith
    calc √(2 * (√s₀ + j * g) ^ 2 + M) ≤ √((√2 * (√s₀ + j * g) + √M) ^ 2) := by
          apply Real.sqrt_le_sqrt
          have e : 2 * (√s₀ + j * g) ^ 2 + M = (√2 * (√s₀ + j * g)) ^ 2 + (√M) ^ 2 := by
            rw [mul_pow, h2, hMq]
          rw [e]
          nlinarith
      _ = √2 * (√s₀ + j * g) + √M := Real.sqrt_sq (by positivity)
      _ ≤ _ := hpq
  calc ‖v‖ * ∏ j ∈ Finset.range n, √(2 * (√s₀ + j * g) ^ 2 + M)
      ≤ ‖v‖ * ∏ j ∈ Finset.range n, ((√2 * g + 1) * ((m + j + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod₀ (fun j _ => Real.sqrt_nonneg _) (fun j _ => hf j)) (norm_nonneg _)
    _ = ‖v‖ * ((√2 * g + 1) ^ n * ∏ j ∈ Finset.range n, ((m + j + 1 : ℕ) : ℝ)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    _ ≤ ‖v‖ * ((√2 * g + 1) ^ n * (2 ^ (m + n) * n !)) := by
        gcongr
        exact prod_range_le m n
    _ = ‖v‖ * 2 ^ m * (2 * (√2 * g + 1)) ^ n * n ! := by
        rw [pow_add, mul_pow]
        ring

end Hyp

end SkewFamilyGrowth

end Langlands.Analysis
