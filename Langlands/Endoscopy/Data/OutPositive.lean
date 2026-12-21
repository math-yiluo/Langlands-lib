import Langlands.Group.FormSelfAdjointMean
import Langlands.Group.MatrixPolarCompact
import Langlands.Geometry.Manifold.LinearLieGroup.CompactMaximalTorus
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Positive definite matrices: commutation, roots and logarithms -/

noncomputable section

open Matrix NormedSpace Filter Topology
open Langlands.GroupScheme.GeneralLinear Langlands.Group.AlgebraicMatrixPowers
  Langlands.Group.AlgebraicPolar Langlands.Group.FormSelfAdjointMean Langlands.LinearLieGroup
open scoped ComplexOrder

namespace Langlands.Endoscopy.Data.OutKernel

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

variable {n : ℕ}

/-- The centralizer of any set of invertible matrices is polynomially defined. -/
theorem isPolynomiallyDefined_centralizer (S : Set (GL (Fin n) ℂ)) :
    IsPolynomiallyDefined (Subgroup.centralizer S) := by
  classical
  let M : GL (Fin n) ℂ → Matrix (Fin n) (Fin n) (MvPolynomial (Coordinate (Fin n)) ℂ) :=
    fun y => genericMatrix (Fin n) ℂ * (y : Matrix (Fin n) (Fin n) ℂ).map MvPolynomial.C -
      (y : Matrix (Fin n) (Fin n) ℂ).map MvPolynomial.C * genericMatrix (Fin n) ℂ
  have key : ∀ g y : GL (Fin n) ℂ, ∀ i j : Fin n,
      MvPolynomial.eval (values g) (M y i j) =
        ((g : Matrix (Fin n) (Fin n) ℂ) * y - y * g) i j := by
    intro g y i j
    rw [← MvPolynomial.coe_aeval_eq_eval]
    change ((MvPolynomial.aeval (R := ℂ) (values g)).mapMatrix (M y)) i j = _
    simp only [M, map_sub, map_mul, aeval_mapMatrix_genericMatrix', aeval_mapMatrix_map_C]
  refine ⟨⋃ y ∈ S, Set.range fun p : Fin n × Fin n => M y p.1 p.2, fun g => ?_⟩
  constructor
  · intro hg p hp
    simp only [Set.mem_iUnion, Set.mem_range] at hp
    obtain ⟨y, hy, ⟨i, j⟩, rfl⟩ := hp
    rw [key]
    have h := Subgroup.mem_centralizer_iff.mp hg y hy
    have h' : (g : Matrix (Fin n) (Fin n) ℂ) * y = y * g := by
      rw [← Units.val_mul, ← Units.val_mul, h]
    rw [h', sub_self]
    rfl
  · intro h
    rw [Subgroup.mem_centralizer_iff]
    intro y hy
    apply Units.ext
    ext i j
    have hp := h _ (Set.mem_iUnion₂.mpr ⟨y, hy, ⟨(i, j), rfl⟩⟩)
    rw [key, Matrix.sub_apply, sub_eq_zero] at hp
    simp only [Units.val_mul]
    exact hp.symm

/-- Real powers of a positive definite matrix commute with every invertible matrix commuting
with it. -/
theorem commute_positivePower {g h : GL (Fin n) ℂ} (hg : g.val.PosDef) (hc : Commute h g)
    (r : ℝ) : Commute h (positivePower g hg r) := by
  have hmem : g ∈ Subgroup.centralizer ({h} : Set (GL (Fin n) ℂ)) :=
    Subgroup.mem_centralizer_singleton_iff.mpr hc.eq.symm
  have := positivePower_mem _ (isPolynomiallyDefined_centralizer _) g hg hmem r
  exact (Subgroup.mem_centralizer_singleton_iff.mp this).symm

/-- The product of two commuting positive definite matrices is positive definite. -/
theorem posDef_mul_of_commute {a b : GL (Fin n) ℂ} (ha : a.val.PosDef) (hb : b.val.PosDef)
    (hc : Commute a b) : (a * b).val.PosDef := by
  set s := positivePower a ha (1 / 2)
  have hs : s * s = a := positivePower_half_sq a ha
  have hsb : Commute b s := commute_positivePower ha hc.symm (1 / 2)
  have e : a * b = s * b * s :=
    calc a * b = s * (s * b) := by rw [← hs, mul_assoc]
      _ = s * (b * s) := by rw [hsb.eq]
      _ = s * b * s := by rw [mul_assoc]
  rw [e]
  exact posDef_mul_mul_of_star_eq (star_eq_self_of_posDef (positivePower_posDef a ha _)) hb

/-- Two conjugated positive diagonal powers agree when their diagonal entries do. -/
theorem conjugatedPower_congr (U : GL (Fin n) ℂ) {x y : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (hy : ∀ i, 0 < y i) {r s : ℝ} (h : ∀ i, x i ^ r = y i ^ s) :
    conjugatedPower U x hx r = conjugatedPower U y hy s := by
  unfold conjugatedPower
  congr 1
  apply Units.ext
  simp only [diagonalPower_val]
  congr 1
  funext i
  simp only [Langlands.Group.PositivePowerPolynomial.powerPoint, h i]

/-- A positive definite matrix commutes with every invertible matrix commuting with one of its
positive powers. -/
theorem commute_of_commute_pow {a h : GL (Fin n) ℂ} (ha : a.val.PosDef) {k : ℕ} (hk : 0 < k)
    (hc : Commute h (a ^ k)) : Commute h a := by
  set U := Unitary.toUnits ha.isHermitian.eigenvectorUnitary
  set lam := ha.isHermitian.eigenvalues
  have hlam : ∀ i, 0 < lam i := ha.eigenvalues_pos
  have hx : ∀ i, 0 < lam i ^ k := fun i => pow_pos (hlam i) k
  have ha1 : conjugatedPower U lam hlam 1 = a := positivePower_one a ha
  have hak : conjugatedPower U (fun i => lam i ^ k) hx 1 = a ^ k := by
    rw [← ha1, ← conjugatedPower_natCast]
    exact conjugatedPower_congr U hx hlam fun i => by
      rw [Real.rpow_one, Real.rpow_natCast]
  have hmem : conjugatedPower U (fun i => lam i ^ k) hx 1 ∈
      Subgroup.centralizer ({h} : Set (GL (Fin n) ℂ)) := by
    rw [hak]
    exact Subgroup.mem_centralizer_singleton_iff.mpr hc.eq.symm
  have := conjugatedPower_mem _ (isPolynomiallyDefined_centralizer _) U _ hx hmem (1 / k)
  rw [conjugatedPower_congr U hx hlam (r := 1 / k) (s := 1) fun i => by
    rw [Real.rpow_one, ← Real.rpow_natCast, ← Real.rpow_mul (hlam i).le,
      mul_one_div_cancel (Nat.cast_ne_zero.mpr hk.ne'), Real.rpow_one], ha1] at this
  exact (Subgroup.mem_centralizer_singleton_iff.mp this).symm

/-- **Uniqueness of positive roots.** Two positive definite matrices with the same positive
power are equal. -/
theorem eq_of_pow_eq {a b : GL (Fin n) ℂ} (ha : a.val.PosDef) (hb : b.val.PosDef) {k : ℕ}
    (hk : 0 < k) (h : a ^ k = b ^ k) : a = b := by
  have hab : Commute b a := commute_of_commute_pow ha hk (h ▸ Commute.self_pow b k)
  have hc : (a * b⁻¹).val.PosDef := posDef_mul_of_commute ha (posDef_inv hb) hab.symm.inv_right
  have hpow : (a * b⁻¹) ^ k = 1 := by
    rw [hab.symm.inv_right.mul_pow, h, inv_pow, mul_inv_cancel]
  have hfin : IsOfFinOrder (a * b⁻¹) := isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, hpow⟩
  have hcomp : IsCompact ((Subgroup.zpowers (a * b⁻¹) : Subgroup (GL (Fin n) ℂ)) :
      Set (GL (Fin n) ℂ)) := by
    have : Finite (Subgroup.zpowers (a * b⁻¹)) := finite_zpowers.mpr hfin
    exact (Set.toFinite _).isCompact
  have h1 := Langlands.Group.MatrixPolarCompact.eq_one_of_posSemidef _ hcomp (a * b⁻¹)
    (Subgroup.mem_zpowers _) hc.posSemidef
  exact mul_inv_eq_one.mp h1

/-- The exponential of a Hermitian matrix is positive definite. -/
theorem posDef_expUnit_of_isHermitian {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.IsHermitian) :
    (expUnit (Matrix (Fin n) (Fin n) ℂ) X).val.PosDef := by
  set Y := (1 / 2 : ℝ) • X
  have hY : Yᴴ = Y := by
    simp only [Y, conjTranspose_smul, star_trivial, hX.eq]
  have hsplit : expUnit (Matrix (Fin n) (Fin n) ℂ) X =
      star (expUnit (Matrix (Fin n) (Fin n) ℂ) Y) * expUnit (Matrix (Fin n) (Fin n) ℂ) Y := by
    have hstar : star (expUnit (Matrix (Fin n) (Fin n) ℂ) Y) =
        expUnit (Matrix (Fin n) (Fin n) ℂ) Y := by
      apply Units.ext
      rw [Units.coe_star, coe_expUnit, star_eq_conjTranspose]
      show (exp Y)ᴴ = exp Y
      rw [← Matrix.exp_conjTranspose, hY]
    rw [hstar, ← expUnit_add_of_commute (Commute.refl Y)]
    congr 1
    simp only [Y, ← add_smul]
    norm_num
  rw [hsplit]
  exact posDef_star_mul_self _

/-- If `exp (t A) = exp (t B)` for `t = 1/(k+1)`, `k ∈ ℕ`, then `A = B`. -/
theorem eq_of_forall_exp_one_div {A B : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ k : ℕ, exp ((1 / ((k : ℝ) + 1)) • A) = exp ((1 / ((k : ℝ) + 1)) • B)) : A = B := by
  have hA := hasDerivAt_exp_smul_const (𝕂 := ℝ) A (0 : ℝ)
  have hB := hasDerivAt_exp_smul_const (𝕂 := ℝ) B (0 : ℝ)
  have hAB := (hA.sub hB).tendsto_slope_zero
  have hseq : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      Eventually.of_forall fun k => ?_⟩
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    positivity
  have hlim : Tendsto (fun _ : ℕ => (0 : Matrix (Fin n) (Fin n) ℂ)) atTop
      (𝓝 (exp ((0 : ℝ) • A) * A - exp ((0 : ℝ) • B) * B)) :=
    (hAB.comp hseq).congr fun k => by
      show (1 / ((k : ℝ) + 1))⁻¹ • ((exp ((0 + 1 / ((k : ℝ) + 1)) • A) -
        exp ((0 + 1 / ((k : ℝ) + 1)) • B)) - (exp ((0 : ℝ) • A) - exp ((0 : ℝ) • B))) = 0
      rw [zero_add, h k, sub_self, zero_smul, zero_smul, sub_self, sub_self, smul_zero]
  have h0 := tendsto_nhds_unique tendsto_const_nhds hlim
  simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h0
  exact (sub_eq_zero.mp h0.symm)

/-- **Injectivity of the exponential on Hermitian matrices.** -/
theorem eq_of_exp_eq {A B : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (h : exp A = exp B) : A = B := by
  apply eq_of_forall_exp_one_div
  intro k
  set s : ℝ := 1 / ((k : ℝ) + 1)
  have hA' : (s • A).IsHermitian := by
    simp only [IsHermitian, conjTranspose_smul, star_trivial, hA.eq]
  have hB' : (s • B).IsHermitian := by
    simp only [IsHermitian, conjTranspose_smul, star_trivial, hB.eq]
  have hpow : ∀ C : Matrix (Fin n) (Fin n) ℂ,
      expUnit (Matrix (Fin n) (Fin n) ℂ) (s • C) ^ (k + 1) =
        expUnit (Matrix (Fin n) (Fin n) ℂ) C := by
    intro C
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, coe_expUnit, coe_expUnit, ← NormedSpace.exp_nsmul]
    congr 1
    have : ((k + 1 : ℕ) : ℝ) * s = 1 := by
      simp only [s, Nat.cast_add, Nat.cast_one]
      field_simp
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, this, one_smul]
  have := eq_of_pow_eq (posDef_expUnit_of_isHermitian hA') (posDef_expUnit_of_isHermitian hB')
    k.succ_pos (by rw [hpow, hpow]; exact Units.ext (by rw [coe_expUnit, coe_expUnit]; exact h))
  have e := congrArg Units.val this
  rw [coe_expUnit, coe_expUnit] at e
  exact e

/-- The logarithm of a positive definite matrix, computed in its Hermitian spectral basis. -/
def posLog (g : GL (Fin n) ℂ) (hg : g.val.PosDef) : Matrix (Fin n) (Fin n) ℂ :=
  (hg.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
    diagonal (fun i => ((Real.log (hg.isHermitian.eigenvalues i) : ℝ) : ℂ)) *
    star (hg.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)

theorem posLog_isHermitian (g : GL (Fin n) ℂ) (hg : g.val.PosDef) : (posLog g hg).IsHermitian := by
  unfold posLog
  rw [star_eq_conjTranspose]
  apply isHermitian_mul_mul_conjTranspose
  rw [IsHermitian, diagonal_conjTranspose]
  congr 1
  funext i
  simp [Complex.conj_ofReal]

/-- `exp (t log g) = g ^ t` for the positive powers of `Langlands.Group.AlgebraicPolar`. -/
theorem exp_smul_posLog (g : GL (Fin n) ℂ) (hg : g.val.PosDef) (t : ℝ) :
    exp (t • posLog g hg) = (positivePower g hg t : Matrix (Fin n) (Fin n) ℂ) := by
  set U := hg.isHermitian.eigenvectorUnitary
  set lam := hg.isHermitian.eigenvalues
  change exp (t • posLog g hg) = (U : Matrix (Fin n) (Fin n) ℂ) *
    diagonal (Langlands.Group.PositivePowerPolynomial.powerPoint lam t) *
    star (U : Matrix (Fin n) (Fin n) ℂ)
  have hinv : star (U : Matrix (Fin n) (Fin n) ℂ) = (U : Matrix (Fin n) (Fin n) ℂ)⁻¹ :=
    (Matrix.inv_eq_left_inv (Unitary.coe_star_mul_self U)).symm
  have hunit : IsUnit (U : Matrix (Fin n) (Fin n) ℂ) :=
    ⟨Unitary.toUnits U, rfl⟩
  have hsm : t • posLog g hg = (U : Matrix (Fin n) (Fin n) ℂ) *
      (t • diagonal (fun i => ((Real.log (lam i) : ℝ) : ℂ))) *
      (U : Matrix (Fin n) (Fin n) ℂ)⁻¹ := by
    unfold posLog
    rw [hinv, Matrix.mul_smul, Matrix.smul_mul]
  rw [hsm, Matrix.exp_conj _ _ hunit, hinv]
  congr 2
  rw [← diagonal_smul, Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.exp_def]
  show exp (t • ((Real.log (lam i) : ℝ) : ℂ)) = ((lam i ^ t : ℝ) : ℂ)
  rw [Real.rpow_def_of_pos (hg.eigenvalues_pos i), ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp,
    Complex.real_smul, Complex.ofReal_mul, mul_comm]

/-- The unit version of `exp_smul_posLog`. -/
theorem expUnit_smul_posLog (g : GL (Fin n) ℂ) (hg : g.val.PosDef) (t : ℝ) :
    expUnit (Matrix (Fin n) (Fin n) ℂ) (t • posLog g hg) = positivePower g hg t :=
  Units.ext (by rw [coe_expUnit]; exact exp_smul_posLog g hg t)

/-- `exp (log g) = g`. -/
theorem expUnit_posLog (g : GL (Fin n) ℂ) (hg : g.val.PosDef) :
    expUnit (Matrix (Fin n) (Fin n) ℂ) (posLog g hg) = g := by
  have := expUnit_smul_posLog g hg 1
  rwa [one_smul, positivePower_one] at this

/-- A matrix commuting with every `exp (t Y)`, `t` real, commutes with `Y`. -/
theorem commute_of_forall_commute_expUnit_smul {a Y : Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ t : ℝ, Commute a
      (expUnit (Matrix (Fin n) (Fin n) ℂ) (t • Y) : Matrix (Fin n) (Fin n) ℂ)) :
    Commute a Y :=
  commute_of_forall_commute_exp fun t => by
    have := h t
    rwa [coe_expUnit] at this

/-- An invertible matrix commuting with a positive definite matrix commutes with its
logarithm. -/
theorem commute_posLog {g h : GL (Fin n) ℂ} (hg : g.val.PosDef) (hc : Commute h g) :
    Commute (h : Matrix (Fin n) (Fin n) ℂ) (posLog g hg) := by
  apply commute_of_forall_commute_exp
  intro t
  have e : exp (t • posLog g hg) = _ := exp_smul_posLog g hg t
  have hc' := (commute_positivePower hg hc t).units_val
  rw [← e] at hc'
  exact hc'

/-- The logarithm of a positive definite element of a closed polynomially defined subgroup lies
in the Lie algebra of the subgroup. -/
theorem posLog_mem_lieSubmodule {H : Subgroup (GL (Fin n) ℂ)} (hP : IsPolynomiallyDefined H)
    (hH : IsClosed (H : Set (GL (Fin n) ℂ))) {g : GL (Fin n) ℂ} (hg : g.val.PosDef)
    (hgH : g ∈ H) : posLog g hg ∈ lieSubmodule H hH := by
  show ∀ t : ℝ, expUnit (Matrix (Fin n) (Fin n) ℂ) (t • posLog g hg) ∈ H
  intro t
  have : expUnit (Matrix (Fin n) (Fin n) ℂ) (t • posLog g hg) = positivePower g hg t :=
    Units.ext (by rw [coe_expUnit]; exact exp_smul_posLog g hg t)
  rw [this]
  exact positivePower_mem H hP g hg hgH t

end Langlands.Endoscopy.Data.OutKernel
