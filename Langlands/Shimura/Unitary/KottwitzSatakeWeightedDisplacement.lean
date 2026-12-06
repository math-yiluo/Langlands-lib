import Langlands.Shimura.Unitary.KottwitzSatakeDisplacementDeterminant
import Langlands.Shimura.Unitary.KottwitzSatakeWeylPoints
import Mathlib.Order.Interval.Finset.Fin

/-! # The Weyl-invariant displacement determinant after Satake normalization -/

noncomputable section

open NumberField
open scoped Classical

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual

private abbrev OffDiag (n : ℕ) := {j : Fin n × Fin n // j.1 ≠ j.2}

private def offDiagonalOrder (n : ℕ) :
    StrictUpperPosition n ⊕ StrictUpperPosition n ≃ OffDiag n where
  toFun
    | .inl j => ⟨j.val, j.property.ne⟩
    | .inr j => ⟨j.val.swap, j.property.ne'⟩
  invFun j :=
    if h : j.val.1 < j.val.2 then .inl ⟨j.val, h⟩
    else .inr ⟨j.val.swap, lt_of_le_of_ne (le_of_not_gt h) j.property.symm⟩
  left_inv := by
    rintro (j | j)
    · simp [j.property]
    · simp [not_lt_of_ge j.property.le]
  right_inv := by
    intro j
    by_cases h : j.val.1 < j.val.2 <;> simp [h]

/-- The absolute value of the full root product on the selected diagonal factors. -/
def geometricDiagonalDiscriminant {L τ : Type*} [NormedField L] [Fintype τ] {n : ℕ}
    (d : τ → Fin n → L) : ℝ :=
  ∏ i, ∏ j : OffDiag n, ‖1 - d i j.val.2 / d i j.val.1‖

theorem geometricDiagonalDiscriminant_perm {L τ : Type*} [NormedField L] [Fintype τ] {n : ℕ}
    (d : τ → Fin n → L) (s : τ → Equiv.Perm (Fin n)) :
    geometricDiagonalDiscriminant (fun i => d i ∘ s i) = geometricDiagonalDiscriminant d := by
  unfold geometricDiagonalDiscriminant
  apply Finset.prod_congr rfl
  intro i _
  let e : OffDiag n ≃ OffDiag n :=
    (Equiv.prodCongr (s i) (s i)).subtypeEquiv (fun j => (s i).injective.ne_iff.symm)
  exact e.prod_comp (fun j => ‖1 - d i j.val.2 / d i j.val.1‖)

private theorem upperDisplacement_sq {L : Type*} [NormedField L] {n : ℕ} (d : Fin n → L)
    (hd : ∀ i, d i ≠ 0) :
    (∏ j : StrictUpperPosition n, ‖1 - d j.val.2 / d j.val.1‖) ^ 2 =
      (∏ j : OffDiag n, ‖1 - d j.val.2 / d j.val.1‖) *
        (∏ j : StrictUpperPosition n, ‖d j.val.2 / d j.val.1‖) := by
  let u := fun j : OffDiag n => ‖1 - d j.val.2 / d j.val.1‖
  have h := (offDiagonalOrder n).prod_comp u
  rw [Fintype.prod_sum_type] at h
  change (∏ j : StrictUpperPosition n, ‖1 - d j.val.2 / d j.val.1‖) *
    (∏ j : StrictUpperPosition n, ‖1 - d j.val.1 / d j.val.2‖) = ∏ j : OffDiag n, u j at h
  change _ = (∏ j : OffDiag n, u j) * _
  rw [pow_two, ← h, mul_assoc]
  congr 1
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  have hr : (d j.val.1 / d j.val.2) * (d j.val.2 / d j.val.1) = 1 := by
    field_simp [hd]
  have he : (1 - d j.val.1 / d j.val.2) * (d j.val.2 / d j.val.1) =
      -(1 - d j.val.2 / d j.val.1) := by
    rw [sub_mul, one_mul, hr]
    ring
  rw [← norm_mul, he, norm_neg]

private theorem sum_strictUpper_sub {n : ℕ} (x : Fin n → ℤ) :
    (∑ j : StrictUpperPosition n, (x j.val.1 - x j.val.2)) =
      ∑ k : Fin n, ((n : ℤ) - 1 - 2 * (k : ℤ)) * x k := by
  have h (g : Fin n × Fin n → ℤ) :
      (∑ j : StrictUpperPosition n, g j.val) =
        ∑ i : Fin n, ∑ j : Fin n, if i < j then g (i, j) else 0 := by
    rw [← Finset.sum_subtype (Finset.univ.filter (fun j : Fin n × Fin n => j.1 < j.2))
      (p := fun j => j.1 < j.2) (by simp) g, Finset.sum_filter, Fintype.sum_prod_type]
  have hleft :
      (∑ j : StrictUpperPosition n, x j.val.1) =
        ∑ k : Fin n, ((n - 1 - k.val : ℕ) : ℤ) * x k := by
    rw [h (fun j => x j.1)]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.sum_filter]
    have hfilter : Finset.univ.filter (fun j => k < j) = Finset.Ioi k := by
      ext j
      simp
    rw [hfilter]
    simp [Finset.sum_const, Fin.card_Ioi]
  have hright :
      (∑ j : StrictUpperPosition n, x j.val.2) = ∑ k : Fin n, (k : ℤ) * x k := by
    rw [h (fun j => x j.2), Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    rw [← Finset.sum_filter]
    have hfilter : Finset.univ.filter (fun j => j < k) = Finset.Iio k := by
      ext j
      simp
    rw [hfilter]
    simp [Finset.sum_const, Fin.card_Iio]
  rw [Finset.sum_sub_distrib, hleft, hright, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  have hk : ((n - 1 - k.val : ℕ) : ℤ) = (n : ℤ) - 1 - (k : ℤ) := by omega
  rw [hk]
  ring

variable {E : Type*} {K : Type*} {A : Type*}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} {hΦ : IsCMSection E K Φ}
variable {S : Type*} [Field S] [Algebra ℚ S]
variable {C : GeometricChart c θ} {e : S →ₐ[ℚ] PadicAlgCl p}

local notation "G" => σ.rationalInvolution.Points S
local notation "L" => PadicAlgCl p
local notation "ε" => cmFactorEmbeddingEquiv Φ hΦ
local notation "Pos" => (E →+* ℝ) × StrictUpperPosition n

theorem IsWeylPoint.conj_diagonal {s : (E →+* ℝ) → Equiv.Perm (Fin n)} {g t : G}
    (hg : IsWeylPoint hΦ C e s g) {i : K →+* ℂ} {d : Fin n → L}
    (hd : pointMatrices C e t i = Matrix.diagonal d) :
    pointMatrices C e (g * t * g⁻¹) i = Matrix.diagonal (d ∘ labelledWeylInverse hΦ s i) := by
  let π := labelledWeylInverse hΦ s i
  have hπ : (π⁻¹).permMatrix L * π.permMatrix L = 1 := by
    rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  have hginv : pointMatrices C e g⁻¹ i = (π⁻¹).permMatrix L := calc
    _ = 1 * pointMatrices C e g⁻¹ i := (Matrix.one_mul _).symm
    _ = (π⁻¹).permMatrix L * π.permMatrix L * pointMatrices C e g⁻¹ i := by rw [hπ]
    _ = _ := by rw [Matrix.mul_assoc, ← hg i, pointMatrices_mul_inv, Matrix.mul_one]
  rw [pointMatrices_mul, pointMatrices_mul, hg i, hd, hginv]
  apply Matrix.mulVec_injective
  funext v k
  simp [π, ← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec, Matrix.mulVec_diagonal,
    Function.comp_apply, Equiv.Perm.inv_def]

variable [CharZero S] [Module.Finite ℚ A]
variable (hn : 0 < n) (f : BaseField p →ₐ[ℚ] S) (he : e.comp f = baseEmbedding p)

local notation "detAt(" t ", " h ")" =>
  (LinearEquiv.det (gradedUpperSkewDisplacementEquiv C e t h) : S)

include hn he in
/-- The square of the weighted geometric norm of the displacement determinant
is the full root product on the selected diagonal factors. -/
theorem sq_weightedDisplacement (a : Cocharacter E n) (t : G)
    (ht : IsRegularDiagonalPoint (C := C) (e := e) t)
    (hN : ∀ i k, ‖pointMatrices C e t i k k‖ =
      ‖(p : L)‖ ^ labelledExponent hΦ a i k) :
    (‖e (detAt(t, ht))‖ * Real.sqrt (p : ℝ) ^ (-twoRhoPairing a)) ^ 2 =
      geometricDiagonalDiscriminant (fun i k => pointMatrices C e t (ε (i, true)) k k) := by
  have hregular := ht
  choose d _ hd using hregular
  let dPlus (i : E →+* ℝ) := d (ε (i, true))
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hpNorm : ‖(p : L)‖ = (p : ℝ)⁻¹ := by
    rw [← PadicAlgCl.spectralNorm_eq, ← map_natCast (algebraMap ℚ_[p] L),
      spectralNorm_extends, Padic.norm_p]
  have hdN (i : E →+* ℝ) (k : Fin n) : ‖dPlus i k‖ = (p : ℝ) ^ (-a.2 i k) := by
    simpa only [hd, Matrix.diagonal_apply_eq, dPlus, hpNorm, labelledExponent,
      Equiv.symm_apply_apply, cocharExtend, ite_true, inv_zpow, zpow_neg] using hN (ε (i, true)) k
  have hd0 (i : E →+* ℝ) (k : Fin n) : dPlus i k ≠ 0 := by
    apply norm_ne_zero_iff.mp
    rw [hdN]
    exact zpow_ne_zero _ hp.ne'
  let α (j : Pos) := dPlus j.1 j.2.val.2 / dPlus j.1 j.2.val.1
  have hdet : ‖e (detAt(t, ht))‖ = ∏ j : Pos, ‖1 - α j‖ := by
    rw [det_gradedUpperSkewDisplacementEquiv C e f he hn t ht,
      embedding_det_upperSkewDisplacement hΦ C e f he hn t d hd, norm_prod]
  have hsq :
      (∏ j : Pos, ‖1 - α j‖) ^ 2 =
        geometricDiagonalDiscriminant dPlus * (∏ j : Pos, ‖α j‖) := by
    simp only [Fintype.prod_prod_type, ← Finset.prod_pow, geometricDiagonalDiscriminant,
      ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    simpa only [Finset.prod_pow, α] using upperDisplacement_sq (dPlus i) (hd0 i)
  let diff (j : Pos) := a.2 j.1 j.2.val.1 - a.2 j.1 j.2.val.2
  have hsum : (∑ j : Pos, diff j) = twoRhoPairing a := by
    rw [Fintype.sum_prod_type, twoRhoPairing]
    exact Finset.sum_congr rfl (fun i _ => sum_strictUpper_sub (a.2 i))
  have hprod : (∏ j : Pos, ‖α j‖) = (p : ℝ) ^ twoRhoPairing a := calc
    _ = ∏ j : Pos, (p : ℝ) ^ diff j := by
      apply Finset.prod_congr rfl
      intro j _
      dsimp only [α]
      rw [norm_div, hdN, hdN, ← zpow_sub₀ hp.ne']
      congr 1
      dsimp [diff]
      ring
    _ = _ := by
      have h := congrArg (fun u : ℝˣ => (u : ℝ))
        (units_zpow_sum (Units.mk0 (p : ℝ) hp.ne') Finset.univ diff)
      simpa only [Units.val_zpow_eq_zpow_val, Units.coe_prod, Units.val_mk0, hsum] using h.symm
  have hsqrt : (Real.sqrt (p : ℝ) ^ (-twoRhoPairing a)) ^ 2 = (p : ℝ) ^ (-twoRhoPairing a) := by
    rw [pow_two, ← mul_zpow, Real.mul_self_sqrt hp.le]
  rw [hdet, mul_pow, hsq, hprod, hsqrt, mul_assoc, ← zpow_add₀ hp.ne',
    add_neg_cancel, zpow_zero, mul_one]
  congr 1
  funext i k
  simp [hd, dPlus]

include hn he in
/-- Weyl conjugation preserves the displacement determinant after weighting
by the normalized Satake factor. -/
theorem IsWeylPoint.conj_regular_weightedDisplacement
    {s : (E →+* ℝ) → Equiv.Perm (Fin n)} {g t : G}
    (hg : IsWeylPoint hΦ C e s g) (a : Cocharacter E n)
    (ht : IsRegularDiagonalPoint (C := C) (e := e) t)
    (hN : ∀ i k, ‖pointMatrices C e t i k k‖ =
      ‖(p : L)‖ ^ labelledExponent hΦ a i k) :
    ∃ ht' : IsRegularDiagonalPoint (C := C) (e := e) (g * t * g⁻¹),
      ‖e (detAt(g * t * g⁻¹, ht'))‖ * Real.sqrt (p : ℝ) ^ (-twoRhoPairing (weylAct s a)) =
        ‖e (detAt(t, ht))‖ * Real.sqrt (p : ℝ) ^ (-twoRhoPairing a) := by
  have hregular := ht
  choose d hi hd using hregular
  let π := labelledWeylInverse hΦ s
  have hd' i := hg.conj_diagonal (hd i)
  have ht' : IsRegularDiagonalPoint (C := C) (e := e) (g * t * g⁻¹) :=
    fun i => ⟨d i ∘ π i, (hi i).comp (π i).injective, hd' i⟩
  have hN' (i : K →+* ℂ) (k : Fin n) : ‖pointMatrices C e (g * t * g⁻¹) i k k‖ =
      ‖(p : L)‖ ^ labelledExponent hΦ (weylAct s a) i k := by
    rw [hd' i, Matrix.diagonal_apply_eq, labelledExponent_weylAct]
    simpa only [hd, Matrix.diagonal_apply_eq, Function.comp_apply, π] using hN i (π i k)
  refine ⟨ht', (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_⟩
  rw [sq_weightedDisplacement hn f he (weylAct s a) _ ht' hN',
    sq_weightedDisplacement hn f he a _ ht hN]
  simpa only [hd', hd, Matrix.diagonal_apply_eq] using
    geometricDiagonalDiscriminant_perm (fun i => d (ε (i, true))) (fun i => π (ε (i, true)))

end Langlands.Shimura.KottwitzLocal
