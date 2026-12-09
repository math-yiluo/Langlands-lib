import Langlands.Representation.RealReductive.UnitaryCartan.CasimirShift.DeterminantTwist
import Langlands.Representation.RealReductive.UnitaryCartan.CasimirShift.SchurMatrix

/-! # The trace Casimir on determinant-twisted Jacobi–Trudi functions -/

noncomputable section

open Finset Langlands.LinearLieGroup
open scoped ContDiff

namespace Langlands.RealReductive.UnitaryCasimir

variable {ι : Type*} [Fintype ι] {n : ℕ}

attribute [local instance] productMatricesNormedRing productMatricesNormedAlgebra

local notation "A" => ProductMatrices ι n
local notation "S" => smoothFunctions A
local notation "J" => (ι × Fin n × Fin n) × Bool

variable [DecidableEq ι] (p : ι → ℕ)

/-- The product rule for the trace Casimir with its first-derivative pairing. -/
theorem operator_mul {F H : A → ℂ} (hF : ContDiff ℝ ∞ F) (hH : ContDiff ℝ ∞ H) (M : A) :
    operator p (F * H) M = operator p F M * H M + 2 * derivativePair p F H M + F M * operator p H M := by
  have hD (X : A) : leftInvariantDeriv X (leftInvariantDeriv X (F * H)) M =
      leftInvariantDeriv X (leftInvariantDeriv X F) M * H M +
        2 * (leftInvariantDeriv X F M * leftInvariantDeriv X H M) +
        F M * leftInvariantDeriv X (leftInvariantDeriv X H) M := by
    let f : S := ⟨F, hF⟩
    let h : S := ⟨H, hH⟩
    let D := smoothInvariantDeriv X
    have he : D (D (f * h)) =
        f * D (D h) + D h * D f + (h * D (D f) + D f * D h) := by
      rw [D.leibniz f h, smul_eq_mul, smul_eq_mul, map_add, D.leibniz f (D h),
        D.leibniz h (D f)]
      simp only [smul_eq_mul]
    have hM := congrArg (fun z : S => z.val M) he
    change leftInvariantDeriv X (leftInvariantDeriv X (F * H)) M = _ at hM
    rw [hM]
    change F M * leftInvariantDeriv X (leftInvariantDeriv X H) M +
      leftInvariantDeriv X H M * leftInvariantDeriv X F M +
      (H M * leftInvariantDeriv X (leftInvariantDeriv X F) M +
        leftInvariantDeriv X F M * leftInvariantDeriv X H M) = _
    ring
  simp only [operator, derivativePair, RCLike.real_smul_eq_coe_smul (K := ℂ), smul_eq_mul]
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [hD]
  ring

private theorem sum_weightOffsets (n : ℕ) :
    ∑ a : Fin n, ((n : ℤ) - 1 - 2 * a.val) = 0 := by
  cases n with
  | zero => simp
  | succ r =>
      let c (a : Fin (r + 1)) : ℤ := ((r + 1 : ℕ) : ℤ) - 1 - 2 * a.val
      have hrev : (∑ a : Fin (r + 1), c a.rev) = ∑ a, c a := Equiv.sum_comp Fin.revPerm c
      have hpair (a : Fin (r + 1)) : c a + c a.rev = 0 := by
        have ha : (a.val : ℤ) + (a.rev.val : ℤ) = r := by exact_mod_cast Fin.add_rev_cast a
        simp only [c, Nat.cast_add, Nat.cast_one]
        linarith
      have hz : (∑ a, c a) + ∑ a : Fin (r + 1), c a.rev = 0 := by
        rw [← Finset.sum_add_distrib]
        simp only [hpair, Finset.sum_const_zero]
      rw [hrev] at hz
      change (∑ a, c a) = 0
      omega

private theorem weightCasimir_add_const (α : Fin n → ℤ) (m : ℤ) :
    weightCasimir (fun a => α a + m) =
      weightCasimir α + 2 * m * (∑ a, α a) + (n : ℤ) * m ^ 2 := by
  have h (a : Fin n) :
      (α a + m) * (α a + m + (n : ℤ) - 1 - 2 * a.val) =
        α a * (α a + n - 1 - 2 * a.val) + 2 * m * α a + m ^ 2 +
          m * ((n : ℤ) - 1 - 2 * a.val) := by ring
  simp only [weightCasimir, h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sum_weightOffsets, mul_zero, add_zero]

omit [Fintype ι] [DecidableEq ι] in
/-- The Jacobi–Trudi function of one factor multiplied by an integer determinant twist. -/
def twistedJacobiTrudi (i : ι) (α : Fin n → ℤ) (m : ℤ) : A → ℂ :=
  factorJacobiTrudi i α * determinantTwist i m

omit [DecidableEq ι] in
theorem contDiff_twistedJacobiTrudi (i : ι) (α : Fin n → ℤ) (m : ℤ) :
    ContDiff ℝ ∞ (twistedJacobiTrudi i α m) :=
  (contDiff_matrixJacobiTrudi i α).mul (contDiff_determinantTwist i m)

/-- Twisting shifts each entry of the weight by the exponent of the determinant. -/
theorem operator_twistedJacobiTrudi (i : ι) (α : Fin n → ℤ) (hα : ∀ a, 0 ≤ α a)
    (m : ℤ) (M : A) :
    operator p (twistedJacobiTrudi i α m) M =
      (weightCasimir (fun a => α a + m) : ℂ) * twistedJacobiTrudi i α m M := by
  rw [twistedJacobiTrudi, operator_mul p (contDiff_matrixJacobiTrudi i α)
      (contDiff_determinantTwist i m),
    operator_matrixJacobiTrudi p i α hα, operator_determinantTwist p,
    derivativePair_matrixJacobiTrudi_of_trace p i i α hα
      (contDiff_determinantTwist i m) (m : ℂ) M
      (fun X => leftInvariantDeriv_determinantTwist p i m X M),
    ite_eq_left rfl, weightCasimir_add_const]
  push_cast
  change _ = _ * (factorJacobiTrudi i α M * determinantTwist i m M)
  ring

omit [Fintype ι] in
private theorem direction_apply_ne (d : J) (i : ι) (hi : i ≠ d.1.1) :
    (direction p d.1 d.2 : A) i = 0 := by
  obtain ⟨⟨j, a, b⟩, e⟩ := d
  have hij : i ≠ j := hi
  have hunit (u v : Fin n) : factorUnit (j, u, v) i = 0 := by simp [factorUnit, hij]
  let σ := productUnitaryInvolution ι n p
  have hadj : σ (factorUnit (j, a, b)) i = 0 := by
    change (productUnitaryInvolution ι n p) (factorUnit (j, a, b)) i = 0
    rw [adjoint_factorUnit]
    simp [Pi.smul_apply, hunit]
  cases e
  · change factorUnit (j, a, b) i - σ (factorUnit (j, a, b)) i = 0
    rw [hunit, hadj, sub_self]
  · change Complex.I • (factorUnit (j, a, b) i + σ (factorUnit (j, a, b)) i) = 0
    rw [hunit, hadj, add_zero, smul_zero]

omit [DecidableEq ι] in
private theorem leftInvariantDeriv_eq_zero_of_const_on_line (X M : A) {F : A → ℂ}
    (hF : DifferentiableAt ℝ F M) (h : ∀ t : ℝ, F (M + t • (M * X)) = F M) :
    leftInvariantDeriv X F M = 0 := by
  have hline : HasDerivAt (fun t : ℝ => M + t • (M * X)) (M * X) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (x := (0 : ℝ))).smul_const (M * X)).const_add M
  have hcomp := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  simp only [Function.comp_def, h] at hcomp
  exact hcomp.unique (hasDerivAt_const (0 : ℝ) (F M))

omit [Fintype ι] [DecidableEq ι] in
private theorem twistedJacobiTrudi_congr (i : ι) (α : Fin n → ℤ) (m : ℤ) {M N : A}
    (h : M i = N i) : twistedJacobiTrudi i α m M = twistedJacobiTrudi i α m N := by
  cases m <;> simp only [twistedJacobiTrudi, Pi.mul_apply, factorJacobiTrudi, determinantTwist, h]

private theorem derivativePair_twistedJacobiTrudi_prod (s : Finset ι) (i : ι) (hi : i ∉ s)
    (α : ι → Fin n → ℤ) (m : ι → ℤ) (M : A) :
    derivativePair p (twistedJacobiTrudi i (α i) (m i))
      (fun N => ∏ j ∈ s, twistedJacobiTrudi j (α j) (m j) N) M = 0 := by
  unfold derivativePair
  apply Finset.sum_eq_zero
  intro d _
  let X : A := direction p d.1 d.2
  have hline (j : ι) (hj : j ≠ d.1.1) (t : ℝ) : (M + t • (M * X)) j = M j := by
    simp [X, Pi.mul_apply, Pi.smul_apply, direction_apply_ne p d j hj]
  by_cases h : i = d.1.1
  · have hzero : leftInvariantDeriv X (fun N => ∏ j ∈ s, twistedJacobiTrudi j (α j) (m j) N) M = 0 := by
      apply leftInvariantDeriv_eq_zero_of_const_on_line X M
        ((contDiff_prod fun j _ => contDiff_twistedJacobiTrudi j (α j) (m j)).differentiable (by simp) M)
      intro t
      exact Finset.prod_congr rfl fun j hj => twistedJacobiTrudi_congr j (α j) (m j)
        (hline j (by rintro rfl; exact hi (h ▸ hj)) t)
    rw [hzero, mul_zero, smul_zero]
  · have hzero : leftInvariantDeriv X (twistedJacobiTrudi i (α i) (m i)) M = 0 := by
      exact leftInvariantDeriv_eq_zero_of_const_on_line X M
        ((contDiff_twistedJacobiTrudi i (α i) (m i)).differentiable (by simp) M)
        (fun t => twistedJacobiTrudi_congr i (α i) (m i) (hline i h t))
    rw [hzero, zero_mul, smul_zero]

/-- On a product of determinant-twisted Jacobi–Trudi functions, the trace Casimir
eigenvalue is the sum of the factor eigenvalues. -/
theorem operator_prod_twistedJacobiTrudi (s : Finset ι) (α : ι → Fin n → ℤ)
    (hα : ∀ i a, 0 ≤ α i a) (m : ι → ℤ) (M : A) :
    operator p (fun N => ∏ i ∈ s, twistedJacobiTrudi i (α i) (m i) N) M =
      (∑ i ∈ s, (weightCasimir (fun a => α i a + m i) : ℂ)) *
        ∏ i ∈ s, twistedJacobiTrudi i (α i) (m i) M := by
  induction s using Finset.induction_on with
  | empty =>
      have hD (X : A) : leftInvariantDeriv X (fun _ : A => (1 : ℂ)) = fun _ => 0 :=
        funext fun _ => by simp [leftInvariantDeriv]
      simp only [prod_empty, sum_empty, zero_mul, operator, hD]
      simp [leftInvariantDeriv]
  | insert i s hi ih =>
      let F := twistedJacobiTrudi i (α i) (m i)
      let H : A → ℂ := fun N => ∏ j ∈ s, twistedJacobiTrudi j (α j) (m j) N
      have hprod : (fun N => ∏ j ∈ insert i s, twistedJacobiTrudi j (α j) (m j) N) = F * H :=
        funext fun N => Finset.prod_insert hi
      have hF : ContDiff ℝ ∞ F := contDiff_twistedJacobiTrudi i (α i) (m i)
      have hH : ContDiff ℝ ∞ H := contDiff_prod fun j _ => contDiff_twistedJacobiTrudi j (α j) (m j)
      rw [hprod, operator_mul p hF hH, show F = _ from rfl, show H = _ from rfl,
        operator_twistedJacobiTrudi p i (α i) (hα i), ih,
        derivativePair_twistedJacobiTrudi_prod p s i hi, Finset.sum_insert hi, Finset.prod_insert hi]
      ring

end Langlands.RealReductive.UnitaryCasimir
