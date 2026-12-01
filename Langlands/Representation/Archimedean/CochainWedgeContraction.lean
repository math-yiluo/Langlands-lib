import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Alternating.Curry
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

/-!
# Wedge and contraction operators on alternating maps

For modules `L` and `M` over a commutative ring `R`, a linear map `T : L → End_R(M)` and a
finite family `S_β ∈ End_R(M)`, `E_β ∈ L` indexed by `β ∈ P`, this file defines two operators
on alternating maps `g : L^q → M`:

* the wedge operator `(ε_T g)(x₀, …, x_q) = ∑_j (-1)^j T(x_j) g(x₀, …, x̂_j, …, x_q)`
  (`wedgeOperator`), the Koszul differential of `T` when `L` acts on `M` by commuting operators;
* the contraction `(ι g)(x₁, …, x_{q-1}) = ∑_β S_β g(E_β, x₁, …, x_{q-1})`
  (`contractionOperator`).

It computes `ι ε` and `ε ι` (`contractionOperator_wedgeOperator_apply`,
`wedgeOperator_contractionOperator_apply`). Over `ℂ`, for a sesquilinear form `H` on `M` it
defines the pairing `⟨g, g'⟩ = ∑_s H(g(E_{s_1}, …, E_{s_q}), g'(E_{s_1}, …, E_{s_q}))` over all
tuples `s` of indices (`cochainPairing`), proves `⟨ε φ, ψ⟩ = (q + 1) ⟨φ, ι ψ⟩` for `φ` of
degree `q` when every `S_β` is the `H`-adjoint of `T(E_β)` (`cochainPairing_wedgeOperator`),
and deduces the positivity argument of harmonic theory: if `H` is Hermitian and positive
definite, `(T_r, S_r)` are finitely many pairs with every `S_{r,β}` the `H`-adjoint of
`T_r(E_β)`, and `∑_r (ι_r ε_r + ε_r ι_r) f` vanishes on all tuples of `E`'s, then every `ε_r f`
and every `ι_r f` vanishes on all tuples of `E`'s (`wedgeOperator_eq_zero_of_sum_laplacian`). Two small lemmas pass from tuples of `E`'s to all
arguments (`alternatingMap_eq_zero_of_apply_comp_eq_zero`, for a spanning family `E`) and from
`ι g = 0` to the vanishing of `∑_β S_β g(…, E_β, …)` with `E_β` in any slot
(`sum_apply_update_eq_zero_of_contractionOperator_eq_zero`). See
`CochainWedgeContraction.md`.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Archimedean

universe uR uL uM uN uP uI

section Operators

variable {R : Type uR} [CommRing R] {L : Type uL} [AddCommGroup L] [Module R L]
  {M : Type uM} [AddCommGroup M] [Module R M] {P : Type uP} [Fintype P]

/-- The linear map `x ↦ T(x) ∘ g` from `L` to the alternating maps. -/
def wedgeFactor (T : L →ₗ[R] Module.End R M) {q : ℕ} (g : L [⋀^Fin q]→ₗ[R] M) :
    L →ₗ[R] L [⋀^Fin q]→ₗ[R] M where
  toFun x := (T x).compAlternatingMap g
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

/-- The wedge operator `(ε_T g)(x₀, …, x_q) = ∑_j (-1)^j T(x_j) g(x₀, …, x̂_j, …, x_q)`. -/
def wedgeOperator (T : L →ₗ[R] Module.End R M) {q : ℕ} (g : L [⋀^Fin q]→ₗ[R] M) :
    L [⋀^Fin (q + 1)]→ₗ[R] M :=
  AlternatingMap.alternatizeUncurryFin (wedgeFactor T g)

theorem wedgeOperator_apply (T : L →ₗ[R] Module.End R M) {q : ℕ} (g : L [⋀^Fin q]→ₗ[R] M)
    (x : Fin (q + 1) → L) :
    wedgeOperator T g x =
      ∑ j : Fin (q + 1), ((-1 : ℤ) ^ (j : ℕ)) • T (x j) (g (Fin.removeNth j x)) := by
  simp [wedgeOperator, AlternatingMap.alternatizeUncurryFin_apply, wedgeFactor]

/-- The contraction `(ι g)(x₁, …, x_q) = ∑_β S_β g(E_β, x₁, …, x_q)`. -/
def contractionOperator (S : P → Module.End R M) (E : P → L) {q : ℕ}
    (g : L [⋀^Fin (q + 1)]→ₗ[R] M) : L [⋀^Fin q]→ₗ[R] M :=
  ∑ β, (S β).compAlternatingMap (g.curryLeft (E β))

theorem contractionOperator_apply (S : P → Module.End R M) (E : P → L) {q : ℕ}
    (g : L [⋀^Fin (q + 1)]→ₗ[R] M) (x : Fin q → L) :
    contractionOperator S E g x = ∑ β, S β (g (Fin.cons (E β) x)) := by
  simp only [contractionOperator, FunLike.coe_sum, Finset.sum_apply,
    LinearMap.compAlternatingMap_apply, AlternatingMap.curryLeft_apply_apply]
  rfl

/-- Moving an argument from slot `k` to the front: `g(a, y with y_k deleted) = (-1)^k g(y with
y_k replaced by a)`. -/
theorem map_cons_removeNth {N : Type uN} [AddCommGroup N] [Module R N] {q : ℕ}
    (g : L [⋀^Fin (q + 1)]→ₗ[R] N) (y : Fin (q + 1) → L) (k : Fin (q + 1)) (a : L) :
    g (Fin.cons a (Fin.removeNth k y)) = ((-1 : ℤ) ^ (k : ℕ)) • g (Function.update y k a) := by
  rw [← Fin.insertNth_removeNth, AlternatingMap.map_insertNth, smul_smul, ← pow_add,
    Even.neg_one_pow ⟨k, rfl⟩, one_smul]
  rfl

/-- `ι (ε g)` evaluated at `y`. -/
theorem contractionOperator_wedgeOperator_apply (T : L →ₗ[R] Module.End R M)
    (S : P → Module.End R M) (E : P → L) {q : ℕ} (g : L [⋀^Fin q]→ₗ[R] M) (y : Fin q → L) :
    contractionOperator S E (wedgeOperator T g) y =
      ∑ β, S β (T (E β) (g y)) -
        ∑ k : Fin q, ∑ β, S β (T (y k) (g (Function.update y k (E β)))) := by
  rw [contractionOperator_apply]
  cases q with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
    refine Finset.sum_congr rfl fun β _ => ?_
    have hy : Fin.removeNth 0 (Fin.cons (E β) y : Fin 1 → L) = y := funext fun i => i.elim0
    rw [wedgeOperator_apply, Fin.sum_univ_one, hy]
    simp
  | succ q =>
    have h : ∀ β, wedgeOperator T g (Fin.cons (E β) y) =
        T (E β) (g y) - ∑ k : Fin (q + 1), T (y k) (g (Function.update y k (E β))) := by
      intro β
      rw [wedgeOperator_apply, Fin.sum_univ_succ, sub_eq_add_neg, ← Finset.sum_neg_distrib]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.cons_zero, Fin.removeNth_zero,
        Fin.tail_cons, Fin.cons_succ]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have hr : Fin.removeNth k.succ (Fin.cons (E β) y : Fin (q + 2) → L) =
          Fin.cons (E β) (Fin.removeNth k y) := Fin.cons_comp_succ_succAbove _ _ _
      have hs : ((-1 : ℤ) ^ ((k.succ : Fin (q + 2)) : ℕ)) * (-1) ^ (k : ℕ) = -1 := by
        rw [Fin.val_succ, ← pow_add]
        exact Odd.neg_one_pow ⟨k, by ring⟩
      rw [hr, map_cons_removeNth, map_zsmul, smul_smul, hs, neg_one_smul]
    simp only [h, map_sub, map_sum, Finset.sum_sub_distrib]
    rw [Finset.sum_comm]

/-- `ε (ι g)` evaluated at `y`. -/
theorem wedgeOperator_contractionOperator_apply (T : L →ₗ[R] Module.End R M)
    (S : P → Module.End R M) (E : P → L) {q : ℕ} (g : L [⋀^Fin (q + 1)]→ₗ[R] M)
    (y : Fin (q + 1) → L) :
    wedgeOperator T (contractionOperator S E g) y =
      ∑ k : Fin (q + 1), ∑ β, T (y k) (S β (g (Function.update y k (E β)))) := by
  rw [wedgeOperator_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [contractionOperator_apply]
  simp only [map_cons_removeNth, map_zsmul, map_sum, Finset.smul_sum, smul_smul, ← pow_add,
    Even.neg_one_pow ⟨(k : ℕ), rfl⟩, one_smul]

/-- An alternating map vanishing on all tuples of elements of a spanning family vanishes. -/
theorem alternatingMap_eq_zero_of_apply_comp_eq_zero {N : Type uN} [AddCommGroup N]
    [Module R N] (E : P → L) (hE : ∀ x : L, ∃ c : P → R, x = ∑ β, c β • E β) {q : ℕ}
    (g : L [⋀^Fin q]→ₗ[R] N) (hg : ∀ s : Fin q → P, g (E ∘ s) = 0) : g = 0 := by
  ext x
  choose c hc using hE
  have hx : x = fun i => ∑ β, c (x i) β • E β := funext fun i => hc (x i)
  rw [hx, zero_apply]
  change g.toMultilinearMap (fun i => ∑ β, c (x i) β • E β) = 0
  rw [MultilinearMap.map_sum]
  refine Finset.sum_eq_zero fun s _ => ?_
  rw [MultilinearMap.map_smul_univ]
  change _ • g (E ∘ s) = 0
  rw [hg s, smul_zero]

/-- If the contraction `ι g` vanishes, then `∑_β S_β g(y with y_k replaced by E_β) = 0` for
every slot `k`. -/
theorem sum_apply_update_eq_zero_of_contractionOperator_eq_zero (S : P → Module.End R M)
    (E : P → L) {q : ℕ} (g : L [⋀^Fin (q + 1)]→ₗ[R] M) (hg : contractionOperator S E g = 0)
    (y : Fin (q + 1) → L) (k : Fin (q + 1)) :
    ∑ β, S β (g (Function.update y k (E β))) = 0 := by
  have h := congrArg (fun φ : L [⋀^Fin q]→ₗ[R] M => φ (Fin.removeNth k y)) hg
  simp only [contractionOperator_apply, map_cons_removeNth, map_zsmul,
    zero_apply] at h
  rw [← Finset.smul_sum] at h
  have h2 := congrArg (fun z : M => ((-1 : ℤ) ^ (k : ℕ)) • z) h
  simpa only [smul_smul, ← pow_add, Even.neg_one_pow ⟨(k : ℕ), rfl⟩, one_smul,
    smul_zero] using h2

end Operators

section Pairing

variable {L : Type uL} [AddCommGroup L] [Module ℂ L] {M : Type uM} [AddCommGroup M]
  [Module ℂ M] {P : Type uP} [Fintype P]

/-- The pairing `⟨g, g'⟩ = ∑_s H(g(E_{s_1}, …, E_{s_q}), g'(E_{s_1}, …, E_{s_q}))` of two
alternating maps, summed over all tuples `s` of indices. -/
def cochainPairing (H : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ) (E : P → L) {q : ℕ}
    (g g' : L [⋀^Fin q]→ₗ[ℂ] M) : ℂ :=
  ∑ s : Fin q → P, H (g (E ∘ s)) (g' (E ∘ s))

theorem sesq_zsmul_left (H : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ) (n : ℤ) (z z' : M) :
    H (n • z) z' = n • H z z' := by
  rw [map_zsmul]
  rfl

theorem sesq_zsmul_right (H : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ) (n : ℤ) (z z' : M) :
    H z (n • z') = n • H z z' :=
  map_zsmul _ _ _

theorem comp_insertNth {α β : Type*} {q : ℕ} (E : α → β) (j : Fin (q + 1)) (a : α)
    (t : Fin q → α) : E ∘ Fin.insertNth j a t = Fin.insertNth j (E a) (E ∘ t) := by
  funext i
  refine Fin.succAboveCases j ?_ (fun i => ?_) i <;> simp

/-- For the pairing `cochainPairing`, `⟨ε φ, ψ⟩ = (q + 1) ⟨φ, ι ψ⟩` for `φ` of degree `q` and
`ψ` of degree `q + 1`, when every `S_β` is the `H`-adjoint of `T(E_β)`. The form `H` may be
degenerate; when the pairing is nondegenerate this says that `(q + 1) ι` is the adjoint of
`ε`. -/
theorem cochainPairing_wedgeOperator (H : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ) (E : P → L)
    (T : L →ₗ[ℂ] Module.End ℂ M) (S : P → Module.End ℂ M)
    (hTS : ∀ β z z', H (T (E β) z) z' = H z (S β z')) {q : ℕ}
    (φ : L [⋀^Fin q]→ₗ[ℂ] M) (ψ : L [⋀^Fin (q + 1)]→ₗ[ℂ] M) :
    cochainPairing H E (wedgeOperator T φ) ψ =
      ((q + 1 : ℕ) : ℂ) * cochainPairing H E φ (contractionOperator S E ψ) := by
  unfold cochainPairing
  simp only [wedgeOperator_apply, map_sum, LinearMap.sum_apply, sesq_zsmul_left,
    Function.comp_apply, hTS]
  rw [Finset.sum_comm]
  have hj : ∀ j : Fin (q + 1),
      ∑ s : Fin (q + 1) → P, ((-1 : ℤ) ^ (j : ℕ)) •
          H (φ (Fin.removeNth j (E ∘ s))) (S (s j) (ψ (E ∘ s))) =
        ∑ t : Fin q → P, H (φ (E ∘ t)) (contractionOperator S E ψ (E ∘ t)) := by
    intro j
    rw [← (Fin.insertNthEquiv (fun _ => P) j).sum_comp, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun t _ => ?_
    have he : ∀ β : P, Fin.insertNthEquiv (fun _ => P) j (β, t) = Fin.insertNth j β t :=
      fun _ => rfl
    simp only [he, Fin.insertNth_apply_same, comp_insertNth,
      Fin.removeNth_insertNth, AlternatingMap.map_insertNth, contractionOperator_apply, map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_zsmul, sesq_zsmul_right, smul_smul, ← pow_add, Even.neg_one_pow ⟨(j : ℕ), rfl⟩,
      one_smul]
    rfl
  rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]

variable (H : M →ₗ⋆[ℂ] M →ₗ[ℂ] ℂ) (E : P → L)

theorem re_cochainPairing_comm (hH : ∀ z z', starRingEnd ℂ (H z z') = H z' z) {q : ℕ}
    (g g' : L [⋀^Fin q]→ₗ[ℂ] M) :
    (cochainPairing H E g g').re = (cochainPairing H E g' g).re := by
  unfold cochainPairing
  simp only [Complex.re_sum, ← hH (g _), Complex.conj_re]

theorem re_cochainPairing_self_nonneg (hpos : ∀ z, 0 ≤ (H z z).re) {q : ℕ}
    (g : L [⋀^Fin q]→ₗ[ℂ] M) : 0 ≤ (cochainPairing H E g g).re := by
  unfold cochainPairing
  rw [Complex.re_sum]
  exact Finset.sum_nonneg fun s _ => hpos _

theorem apply_comp_eq_zero_of_re_cochainPairing_self (hpos : ∀ z, 0 ≤ (H z z).re)
    (hdef : ∀ z, (H z z).re ≤ 0 → z = 0) {q : ℕ} (g : L [⋀^Fin q]→ₗ[ℂ] M)
    (hg : (cochainPairing H E g g).re ≤ 0) (s : Fin q → P) : g (E ∘ s) = 0 := by
  unfold cochainPairing at hg
  rw [Complex.re_sum] at hg
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => hpos (g (E ∘ s)))).mp
    (le_antisymm hg (Finset.sum_nonneg fun s _ => hpos _)) s (Finset.mem_univ s)
  exact hdef _ h0.le

/-- **Positivity of the Laplacian.** If `H` is a positive definite Hermitian form, `S_r` is
the `H`-adjoint family of `T_r` for each `r`, and `∑_r (ι_r ε_r + ε_r ι_r) f` vanishes on all
tuples of `E`'s, then so do every `ε_r f` and every `ι_r f`. -/
theorem wedgeOperator_eq_zero_of_sum_laplacian {ι : Type uI} [Fintype ι]
    (T : ι → L →ₗ[ℂ] Module.End ℂ M) (S : ι → P → Module.End ℂ M)
    (hTS : ∀ r β z z', H (T r (E β) z) z' = H z (S r β z'))
    (hH : ∀ z z', starRingEnd ℂ (H z z') = H z' z) (hpos : ∀ z, 0 ≤ (H z z).re)
    (hdef : ∀ z, (H z z).re ≤ 0 → z = 0) {q : ℕ} (f : L [⋀^Fin (q + 1)]→ₗ[ℂ] M)
    (hf : ∀ s : Fin (q + 1) → P, ∑ r, (contractionOperator (S r) E (wedgeOperator (T r) f) (E ∘ s) +
      wedgeOperator (T r) (contractionOperator (S r) E f) (E ∘ s)) = 0) (r : ι) :
    (∀ s : Fin (q + 2) → P, wedgeOperator (T r) f (E ∘ s) = 0) ∧
      ∀ s : Fin q → P, contractionOperator (S r) E f (E ∘ s) = 0 := by
  set X : ι → ℝ := fun r => (cochainPairing H E (wedgeOperator (T r) f)
    (wedgeOperator (T r) f)).re with hX
  set Y : ι → ℝ := fun r => (cochainPairing H E (contractionOperator (S r) E f)
    (contractionOperator (S r) E f)).re with hY
  have hX0 : ∀ r, 0 ≤ X r := fun r => re_cochainPairing_self_nonneg H E hpos _
  have hY0 : ∀ r, 0 ≤ Y r := fun r => re_cochainPairing_self_nonneg H E hpos _
  -- `⟨f, ι ε f⟩` and `⟨f, ε ι f⟩` in terms of `X` and `Y`
  have h1 : ∀ r, X r = ((q + 2 : ℕ) : ℝ) *
      (cochainPairing H E f (contractionOperator (S r) E (wedgeOperator (T r) f))).re := by
    intro r
    simp only [hX, cochainPairing_wedgeOperator H E (T r) (S r) (hTS r)]
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  have h2 : ∀ r, (cochainPairing H E f (wedgeOperator (T r) (contractionOperator (S r) E f))).re =
      ((q + 1 : ℕ) : ℝ) * Y r := by
    intro r
    rw [re_cochainPairing_comm H E hH, cochainPairing_wedgeOperator H E (T r) (S r) (hTS r),
      ← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  -- the pairing of `f` with the vanishing sum
  have hsum : ∑ r, ((cochainPairing H E f (contractionOperator (S r) E
      (wedgeOperator (T r) f))).re + (cochainPairing H E f (wedgeOperator (T r)
        (contractionOperator (S r) E f))).re) = 0 := by
    have : ∑ s : Fin (q + 1) → P, H (f (E ∘ s)) (∑ r, (contractionOperator (S r) E
        (wedgeOperator (T r) f) (E ∘ s) + wedgeOperator (T r) (contractionOperator (S r) E f)
          (E ∘ s))) = 0 := by
      simp only [hf, map_zero, Finset.sum_const_zero]
    simp only [map_sum, map_add] at this
    rw [Finset.sum_comm] at this
    simp only [Finset.sum_add_distrib] at this
    have := congrArg Complex.re this
    simpa only [Complex.re_sum, Complex.add_re, Complex.zero_re, cochainPairing,
      Finset.sum_add_distrib] using this
  have hpos' : ∀ r, 0 ≤ X r + ((q + 2 : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) * Y r) := fun r =>
    add_nonneg (hX0 r) (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hY0 r)))
  have htot : ∑ r, (X r + ((q + 2 : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) * Y r)) = 0 := by
    simp only [h1, ← h2, ← mul_add, ← Finset.mul_sum, hsum, mul_zero]
  have hr := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hpos' r)).mp htot r
    (Finset.mem_univ r)
  have hq1 : (0 : ℝ) < ((q + 1 : ℕ) : ℝ) := by positivity
  have hq2 : (0 : ℝ) < ((q + 2 : ℕ) : ℝ) := by positivity
  have hprod := mul_nonneg hq2.le (mul_nonneg hq1.le (hY0 r))
  have hXr : X r = 0 := by linarith [hX0 r]
  have hYr : Y r = 0 := by
    have h : ((q + 2 : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) * Y r) = 0 := by linarith [hX0 r]
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hq2.ne'
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hq1.ne'
    exact h
  exact ⟨apply_comp_eq_zero_of_re_cochainPairing_self H E hpos hdef _ hXr.le,
    apply_comp_eq_zero_of_re_cochainPairing_self H E hpos hdef _ hYr.le⟩

/-- **Positivity of the Laplacian in degree `0`.** If the real part of `H(z, z)` is
nonnegative and vanishes only for `z = 0`, `S_r` is the `H`-adjoint family of `T_r` for each
`r` (`H(T_r(E_β) z, z') = H(z, S_{r,β} z')`), and `∑_r ι_r ε_r f` vanishes for an alternating
map `f` of degree `0`, then every `ε_r f` vanishes on all tuples of `E`'s. -/
theorem wedgeOperator_eq_zero_of_sum_laplacian_zero {ι : Type uI} [Fintype ι]
    (T : ι → L →ₗ[ℂ] Module.End ℂ M) (S : ι → P → Module.End ℂ M)
    (hTS : ∀ r β z z', H (T r (E β) z) z' = H z (S r β z'))
    (hpos : ∀ z, 0 ≤ (H z z).re) (hdef : ∀ z, (H z z).re ≤ 0 → z = 0)
    (f : L [⋀^Fin 0]→ₗ[ℂ] M)
    (hf : ∀ s : Fin 0 → P, ∑ r, contractionOperator (S r) E (wedgeOperator (T r) f) (E ∘ s) = 0)
    (r : ι) (s : Fin 1 → P) : wedgeOperator (T r) f (E ∘ s) = 0 := by
  set X : ι → ℝ := fun r => (cochainPairing H E (wedgeOperator (T r) f)
    (wedgeOperator (T r) f)).re with hX
  have hX0 : ∀ r, 0 ≤ X r := fun r => re_cochainPairing_self_nonneg H E hpos _
  have h1 : ∀ r, X r = ((0 + 1 : ℕ) : ℝ) *
      (cochainPairing H E f (contractionOperator (S r) E (wedgeOperator (T r) f))).re := by
    intro r
    simp only [hX, cochainPairing_wedgeOperator H E (T r) (S r) (hTS r)]
    rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]
  have hsum : ∑ r, (cochainPairing H E f (contractionOperator (S r) E
      (wedgeOperator (T r) f))).re = 0 := by
    have : ∑ s : Fin 0 → P, H (f (E ∘ s)) (∑ r, contractionOperator (S r) E
        (wedgeOperator (T r) f) (E ∘ s)) = 0 := by
      simp only [hf, map_zero, Finset.sum_const_zero]
    simp only [map_sum] at this
    rw [Finset.sum_comm] at this
    have := congrArg Complex.re this
    simpa only [Complex.re_sum, Complex.zero_re, cochainPairing] using this
  have htot : ∑ r, X r = 0 := by
    simp only [h1, ← Finset.mul_sum, hsum, mul_zero]
  have hr := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => hX0 r)).mp htot r (Finset.mem_univ r)
  exact apply_comp_eq_zero_of_re_cochainPairing_self H E hpos hdef _ hr.le s

end Pairing

end Langlands.Archimedean
