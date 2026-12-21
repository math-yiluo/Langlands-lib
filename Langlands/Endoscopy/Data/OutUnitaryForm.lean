import Langlands.Geometry.Manifold.LinearLieGroup.CompactMaximalTorus
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Solvable

/-! # The trace form on complex matrices

The real bilinear form `B (X, Y) = Re tr (X Yᴴ)` on `M_n(ℂ)` is symmetric, positive definite,
invariant under conjugation by the unitary group, and the commutator with a skew-Hermitian matrix
is skew-adjoint for it. The Lie algebra of a subgroup of the unitary group consists of
skew-Hermitian matrices, and a solvable real Lie algebra of skew-Hermitian matrices is
commutative.
-/

noncomputable section
set_option autoImplicit false

open Matrix NormedSpace Langlands.LinearLieGroup

namespace Langlands.Endoscopy.Data.OutKernel

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

/-- The unitary group `U(n)` as a subgroup of `GL_n(ℂ)`. -/
def unitaryUnits (n : ℕ) : Subgroup (GL (Fin n) ℂ) where
  carrier := {u | (u : Matrix (Fin n) (Fin n) ℂ) ∈ unitaryGroup (Fin n) ℂ}
  one_mem' := (unitaryGroup (Fin n) ℂ).one_mem
  mul_mem' := fun ha hb => (unitaryGroup (Fin n) ℂ).mul_mem ha hb
  inv_mem' := by
    intro u hu
    have h : ((u⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) =
        star (u : Matrix (Fin n) (Fin n) ℂ) :=
      Units.inv_eq_of_mul_eq_one_left (Unitary.star_mul_self_of_mem hu)
    show ((u⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) ∈ unitaryGroup (Fin n) ℂ
    rw [h]
    exact Unitary.star_mem hu

theorem mem_unitaryUnits {u : GL (Fin n) ℂ} :
    u ∈ unitaryUnits n ↔ (u : Matrix (Fin n) (Fin n) ℂ) ∈ unitaryGroup (Fin n) ℂ :=
  Iff.rfl

theorem coe_inv_of_mem_unitaryUnits {u : GL (Fin n) ℂ} (hu : u ∈ unitaryUnits n) :
    ((u⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = (u : Matrix (Fin n) (Fin n) ℂ)ᴴ :=
  Units.inv_eq_of_mul_eq_one_left (Unitary.star_mul_self_of_mem hu)

/-- The real trace form `B (X, Y) = Re tr (X Yᴴ)` on `M_n(ℂ)`. -/
def traceForm (n : ℕ) : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ) :=
  LinearMap.mk₂ ℝ (fun X Y => (trace (X * Yᴴ)).re)
    (fun X X' Y => by rw [add_mul, trace_add, Complex.add_re])
    (fun c X Y => by rw [smul_mul_assoc, trace_smul, Complex.smul_re, smul_eq_mul])
    (fun X Y Y' => by rw [conjTranspose_add, mul_add, trace_add, Complex.add_re])
    (fun c X Y => by
      rw [conjTranspose_smul, star_trivial, mul_smul_comm, trace_smul, Complex.smul_re,
        smul_eq_mul])

theorem traceForm_apply (X Y : Matrix (Fin n) (Fin n) ℂ) :
    traceForm n X Y = (trace (X * Yᴴ)).re :=
  rfl

theorem traceForm_symm (X Y : Matrix (Fin n) (Fin n) ℂ) : traceForm n X Y = traceForm n Y X := by
  simp only [traceForm_apply]
  have h : Y * Xᴴ = (X * Yᴴ)ᴴ := by rw [conjTranspose_mul, conjTranspose_conjTranspose]
  rw [h, trace_conjTranspose, Complex.star_def, Complex.conj_re]

theorem traceForm_self (X : Matrix (Fin n) (Fin n) ℂ) :
    traceForm n X X = ∑ i, ∑ j, Complex.normSq (X i j) := by
  simp only [traceForm_apply, trace, diag, mul_apply, conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

theorem traceForm_pos {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ≠ 0) : 0 < traceForm n X X := by
  rw [traceForm_self]
  obtain ⟨i, j, hij⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hX (Matrix.ext h)
  refine Finset.sum_pos' (fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg _)
    ⟨i, Finset.mem_univ _, ?_⟩
  exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _)
    ⟨j, Finset.mem_univ _, Complex.normSq_pos.2 hij⟩

theorem eq_zero_of_traceForm_self {X : Matrix (Fin n) (Fin n) ℂ} (hX : traceForm n X X = 0) :
    X = 0 := by
  by_contra h
  exact (traceForm_pos h).ne' hX

/-- The commutator with a skew-Hermitian matrix is skew-adjoint for the trace form. -/
theorem traceForm_commutator_skew {Z : Matrix (Fin n) (Fin n) ℂ} (hZ : Zᴴ = -Z)
    (X Y : Matrix (Fin n) (Fin n) ℂ) :
    traceForm n (Z * X - X * Z) Y = -traceForm n X (Z * Y - Y * Z) := by
  have hc : trace (X * Yᴴ * Z) = trace (Z * X * Yᴴ) := by
    rw [trace_mul_comm (X * Yᴴ) Z, ← mul_assoc]
  have key : trace ((Z * X - X * Z) * Yᴴ) = -trace (X * (Z * Y - Y * Z)ᴴ) := by
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hZ]
    simp only [mul_sub, sub_mul, mul_neg, neg_mul, trace_sub, trace_neg, ← mul_assoc, hc]
    ring
  simp only [traceForm_apply, key, Complex.neg_re]

/-- The Lie algebra of a subgroup of `U(n)` consists of skew-Hermitian matrices. -/
theorem conjTranspose_eq_neg_of_mem_lieAlgebra {H : Subgroup (GL (Fin n) ℂ)}
    (hH : H ≤ unitaryUnits n) {X : Matrix (Fin n) (Fin n) ℂ} (hX : X ∈ lieAlgebra H) :
    Xᴴ = -X := by
  have h : ∀ t : ℝ, exp (t • Xᴴ) = exp (t • -X) := by
    intro t
    have hu : exp (t • X) ∈ unitaryGroup (Fin n) ℂ := by
      have := hH (hX t)
      rwa [mem_unitaryUnits, coe_expUnit] at this
    have hstar : (exp (t • X))ᴴ * exp (t • X) = 1 := Unitary.star_mul_self_of_mem hu
    rw [smul_neg, Matrix.exp_neg, Matrix.inv_eq_left_inv hstar, ← Matrix.exp_conjTranspose,
      conjTranspose_smul, star_trivial]
  have d1 := hasDerivAt_exp_smul_const (𝕂 := ℝ) Xᴴ 0
  have d2 := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-X) 0
  have d1' : HasDerivAt (fun u : ℝ => exp (u • -X)) (exp ((0 : ℝ) • Xᴴ) * Xᴴ) 0 :=
    d1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (h t).symm)
  have := d1'.unique d2
  simpa using this

/-- The trace form is an invariant positive form for `U(n)`. -/
theorem isInvariantPositiveForm_traceForm :
    IsInvariantPositiveForm (unitaryUnits n) (traceForm n) where
  symm := traceForm_symm
  pos := fun _ hX => traceForm_pos hX
  conj := by
    intro u hu X Y
    have hu' : (u : Matrix (Fin n) (Fin n) ℂ)ᴴ * u = 1 := Unitary.star_mul_self_of_mem hu
    rw [coe_inv_of_mem_unitaryUnits hu]
    simp only [traceForm_apply, conjTranspose_mul, conjTranspose_conjTranspose]
    have e : (u : Matrix (Fin n) (Fin n) ℂ) * X * (u : Matrix (Fin n) (Fin n) ℂ)ᴴ *
        ((u : Matrix (Fin n) (Fin n) ℂ) * (Yᴴ * (u : Matrix (Fin n) (Fin n) ℂ)ᴴ)) =
        (u : Matrix (Fin n) (Fin n) ℂ) * (X * Yᴴ) * (u : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
      simp only [mul_assoc]
      rw [← mul_assoc (u : Matrix (Fin n) (Fin n) ℂ)ᴴ (u : Matrix (Fin n) (Fin n) ℂ), hu',
        one_mul]
    rw [e, trace_mul_comm, ← mul_assoc, hu', one_mul]
  skew := fun _ hZ X Y =>
    traceForm_commutator_skew (conjTranspose_eq_neg_of_mem_lieAlgebra le_rfl hZ) X Y

/-- In a real Lie algebra of skew-Hermitian matrices, an abelian ideal is central. -/
theorem lie_eq_zero_of_lie_lie_eq_zero {𝔪 : LieSubalgebra ℝ (Matrix (Fin n) (Fin n) ℂ)}
    (hskew : ∀ X ∈ 𝔪, Xᴴ = -X) {a x : 𝔪} (h : ⁅a, ⁅a, x⁆⁆ = 0) : ⁅a, x⁆ = 0 := by
  have ha := hskew a a.2
  have h' : (a : Matrix (Fin n) (Fin n) ℂ) * ⁅a, x⁆ - (⁅a, x⁆ : 𝔪) * a = 0 := by
    have := congrArg (fun y : 𝔪 => (y : Matrix (Fin n) (Fin n) ℂ)) h
    simpa [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket] using this
  have hB : traceForm n (⁅a, x⁆ : 𝔪) (⁅a, x⁆ : 𝔪) = 0 := by
    have e : ((⁅a, x⁆ : 𝔪) : Matrix (Fin n) (Fin n) ℂ) = a * x - x * a := by
      simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket]
    conv_lhs => arg 1; rw [e]
    rw [traceForm_commutator_skew ha, h', map_zero, neg_zero]
  exact Subtype.ext (eq_zero_of_traceForm_self hB)

/-- In a real Lie algebra of skew-Hermitian matrices, a central element of the derived algebra
is zero. -/
theorem eq_zero_of_mem_derived_of_central {𝔪 : LieSubalgebra ℝ (Matrix (Fin n) (Fin n) ℂ)}
    (hskew : ∀ X ∈ 𝔪, Xᴴ = -X) {a : 𝔪}
    (ha : a ∈ (⁅(⊤ : LieIdeal ℝ 𝔪), (⊤ : LieIdeal ℝ 𝔪)⁆ : LieIdeal ℝ 𝔪))
    (hc : ∀ x : 𝔪, ⁅x, a⁆ = 0) : a = 0 := by
  have hzero : ∀ z ∈ Submodule.span ℝ {w : 𝔪 | ∃ x ∈ (⊤ : LieIdeal ℝ 𝔪),
      ∃ y ∈ (⊤ : LieIdeal ℝ 𝔪), ⁅x, y⁆ = w},
      traceForm n (a : Matrix (Fin n) (Fin n) ℂ) (z : Matrix (Fin n) (Fin n) ℂ) = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨x, -, y, -, rfl⟩ := hw
      have hx := hskew x x.2
      have hxa : (x : Matrix (Fin n) (Fin n) ℂ) * a - a * x = 0 := by
        have := congrArg (fun y : 𝔪 => (y : Matrix (Fin n) (Fin n) ℂ)) (hc x)
        simpa [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket] using this
      have e : ((⁅x, y⁆ : 𝔪) : Matrix (Fin n) (Fin n) ℂ) = x * y - y * x := by
        simp [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket]
      rw [e, ← neg_neg (traceForm n _ _), ← traceForm_commutator_skew hx, hxa, map_zero,
        LinearMap.zero_apply, neg_zero]
    | zero => simp
    | add z w _ _ hz hw => simp [hz, hw]
    | smul c z _ hz => simp [hz]
  have hmem : a ∈ Submodule.span ℝ {w : 𝔪 | ∃ x ∈ (⊤ : LieIdeal ℝ 𝔪),
      ∃ y ∈ (⊤ : LieIdeal ℝ 𝔪), ⁅x, y⁆ = w} := by
    rw [← LieSubmodule.lieIdeal_oper_eq_linear_span']
    exact ha
  exact Subtype.ext (eq_zero_of_traceForm_self (hzero a hmem))

/-- **A solvable real Lie algebra of skew-Hermitian matrices is commutative.** -/
theorem commute_of_isSolvable (𝔪 : LieSubalgebra ℝ (Matrix (Fin n) (Fin n) ℂ))
    (hskew : ∀ X ∈ 𝔪, Xᴴ = -X) [LieAlgebra.IsSolvable 𝔪] {X Y : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ 𝔪) (hY : Y ∈ 𝔪) : Commute X Y := by
  set D := LieAlgebra.derivedSeries ℝ 𝔪
  have hsucc : ∀ j, D (j + 1) = ⁅D j, D j⁆ := fun j => by
    simp only [D, LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
  have hone : D 1 = ⁅(⊤ : LieIdeal ℝ 𝔪), (⊤ : LieIdeal ℝ 𝔪)⁆ := by
    rw [hsucc 0]
    rfl
  -- If `D (j + 1) = 0` then `D j` is central, hence zero when `j ≥ 1`.
  have step : ∀ j, D (j + 2) = ⊥ → D (j + 1) = ⊥ := by
    intro j hj
    rw [eq_bot_iff]
    intro a ha
    rw [LieSubmodule.mem_bot]
    have hcen : ∀ x : 𝔪, ⁅x, a⁆ = 0 := by
      intro x
      have hax : ⁅a, x⁆ = 0 := by
        apply lie_eq_zero_of_lie_lie_eq_zero hskew
        have hmem : ⁅a, ⁅a, x⁆⁆ ∈ D (j + 2) := by
          rw [hsucc (j + 1)]
          exact LieSubmodule.lie_mem_lie ha (by rw [← lie_skew]; exact neg_mem (LieSubmodule.lie_mem _ ha))
        rw [hj, LieSubmodule.mem_bot] at hmem
        exact hmem
      rw [← lie_skew, hax, neg_zero]
    apply eq_zero_of_mem_derived_of_central hskew _ hcen
    rw [← hone]
    exact LieAlgebra.derivedSeriesOfIdeal_antitone (R := ℝ) (L := 𝔪) ⊤ (by omega : 1 ≤ j + 1) ha
  have hdown : ∀ m, D (m + 1) = ⊥ → D 1 = ⊥ := by
    intro m
    induction m with
    | zero => exact id
    | succ m ih => exact fun h => ih (step m h)
  obtain ⟨k, hk⟩ := LieAlgebra.IsSolvable.solvable ℝ 𝔪
  have h1 : D 1 = ⊥ := hdown k (eq_bot_iff.2 (hk ▸ LieAlgebra.derivedSeriesOfIdeal_antitone (R := ℝ) (L := 𝔪) ⊤
    (Nat.le_succ k)))
  have hmem : ⁅(⟨X, hX⟩ : 𝔪), (⟨Y, hY⟩ : 𝔪)⁆ ∈ D 1 := by
    rw [hone]
    exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top _) (LieSubmodule.mem_top _)
  rw [h1, LieSubmodule.mem_bot] at hmem
  have := congrArg (fun y : 𝔪 => (y : Matrix (Fin n) (Fin n) ℂ)) hmem
  simp only [LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket] at this
  exact sub_eq_zero.1 (by simpa using this)

end Langlands.Endoscopy.Data.OutKernel
