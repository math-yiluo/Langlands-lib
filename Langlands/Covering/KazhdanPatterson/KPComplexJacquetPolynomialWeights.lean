import Langlands.Covering.KazhdanPatterson.KPComplexJacquetReachability

/-!
# Every polynomial weight is reachable

The holomorphic and antiholomorphic parts of the multiplier of the first-order identity along
`E_{bk}` are the `(k, b)` entries of `n⁻¹ (D_μ + 2πi f) n` and of its conjugate analogue, with
`f` the subdiagonal matrix of ones. The weight induction then shows that every polynomial
function of the coordinates is reachable. See the paired Markdown.
-/

noncomputable section

open scoped ComplexConjugate Manifold ContDiff Matrix.Norms.Operator
open MeasureTheory

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.SeminormBound

open Langlands.Archimedean Langlands.GeneralLinear
open Langlands.KazhdanPatterson.WeightedPolynomial

variable {r : ℕ}

local notation "M" => Matrix (Fin r) (Fin r) ℂ

/-! ### The diagonal coefficients -/

/-- The coefficient of `M_jj` in `∑_{c<d} (M_dd - M_cc)`. -/
def kappa (j : Fin r) : ℂ :=
  ∑ c : Fin r, ∑ d : Fin r, if c < d then ((if d = j then 1 else 0) - (if c = j then 1 else 0)) else 0

theorem divTerm_eq (X : M) (x : Coord r → ℂ) :
    divTerm X x = ∑ j : Fin r, kappa j * conjMat X x j j := by
  set F : Fin r → Fin r → Fin r → ℂ := fun c d j =>
    (if c < d then ((if d = j then 1 else 0) - (if c = j then 1 else 0)) else 0) *
      conjMat X x j j with hF
  have h : ∀ c d : Fin r, (if c < d then conjMat X x d d - conjMat X x c c else 0) =
      ∑ j : Fin r, F c d j := by
    intro c d
    simp only [hF]
    split_ifs with hcd
    · simp only [sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    · simp
  have h2 : ∀ j : Fin r, kappa j * conjMat X x j j = ∑ c : Fin r, ∑ d : Fin r, F c d j := by
    intro j
    simp only [hF, kappa, Finset.sum_mul]
  unfold divTerm
  simp_rw [h, h2]
  calc ∑ c : Fin r, ∑ d : Fin r, ∑ j : Fin r, F c d j
      = ∑ c : Fin r, ∑ j : Fin r, ∑ d : Fin r, F c d j :=
        Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ j : Fin r, ∑ c : Fin r, ∑ d : Fin r, F c d j := Finset.sum_comm

/-- The exponents: `ε = false` for the holomorphic part, `ε = true` for the antiholomorphic part. -/
def muExp (k : Fin r → ℤ) (ε : Bool) (j : Fin r) (s : Fin r → ℂ) : ℂ :=
  s j.rev + (((r : ℂ) - 1) / 2 - ((j.rev : ℕ) : ℂ)) + (if ε then -1 else 1) * ((k j.rev : ℂ) / 2) -
    kappa j

theorem differentiable_muExp (k : Fin r → ℤ) (ε : Bool) (j : Fin r) :
    Differentiable ℂ (muExp k ε j) := by
  unfold muExp
  fun_prop

/-- The subdiagonal matrix of ones. -/
def subdiag : M := fun i l => if (i : ℕ) = l + 1 then 1 else 0

/-- The constant `2πi`. -/
def twoPiI : ℂ := 2 * Real.pi * Complex.I

theorem twoPiI_ne_zero : twoPiI ≠ 0 := by
  unfold twoPiI
  simp [Real.pi_ne_zero, Complex.I_ne_zero]

/-- `D_μ + 2πi f`. -/
def Amat (k : Fin r → ℤ) (ε : Bool) (s : Fin r → ℂ) : M :=
  Matrix.diagonal (fun j => muExp k ε j s) + twoPiI • subdiag

/-- The matrix of functions `n⁻¹ (D_μ + 2πi f) n` for `ε = false`, and
`(conj n)⁻¹ (D_μ + 2πi f) (conj n)` (entrywise conjugates of `n⁻¹` and `n`, the middle factor
with its subdiagonal `+2πi` unchanged) for `ε = true`. -/
def Qmat (k : Fin r → ℤ) (ε : Bool) (s : Fin r → ℂ) : Matrix (Fin r) (Fin r) (PolyFun r) :=
  nInv ε * constMat (Amat k ε s) * nHat ε

theorem trace_mul_Amat (k : Fin r → ℤ) (ε : Bool) (s : Fin r → ℂ) (B : M) :
    (B * Amat k ε s).trace = ∑ j, muExp k ε j s * B j j +
      twoPiI * ∑ i : Fin r, ∑ l : Fin r, if (l : ℕ) = i + 1 then B i l else 0 := by
  rw [Amat, Matrix.mul_add, Matrix.trace_add]
  congr 1
  · simp only [Matrix.trace, Matrix.diag, Matrix.mul_diagonal]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  · rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, subdiag, mul_ite, mul_one, mul_zero]

theorem vMat_adjacent (X : M) (x : Coord r → ℂ) {a b : Fin r} (h : (b : ℕ) = a + 1) :
    vMat X x a b = conjMat X x a b := by
  rw [vMat, Matrix.mul_apply, Finset.sum_eq_single b]
  · have hab : a < b := by rw [Fin.lt_def]; omega
    simp [suPart, hab, unipMat_apply]
  · intro c _ hc
    unfold suPart
    split_ifs with hac
    · rw [unipMat_apply]
      have hcb : ¬ c < b := by
        intro hcb; rw [Fin.lt_def] at hac hcb; apply hc; ext; omega
      simp [hcb, hc]
    · simp
  · simp

theorem adjSum_vField (X : M) (x : Coord r → ℂ) :
    adjSum (vField X x) =
      ∑ i : Fin r, ∑ l : Fin r, if (l : ℕ) = i + 1 then conjMat X x i l else 0 := by
  have hprod : (∑ i : Fin r, ∑ l : Fin r, if (l : ℕ) = i + 1 then conjMat X x i l else 0) =
      ∑ ij : Fin r × Fin r, if (ij.2 : ℕ) = ij.1 + 1 then conjMat X x ij.1 ij.2 else 0 :=
    (Fintype.sum_prod_type (fun ij : Fin r × Fin r =>
      if (ij.2 : ℕ) = ij.1 + 1 then conjMat X x ij.1 ij.2 else 0)).symm
  rw [hprod]
  unfold adjSum vField coordsOf
  have hsub : (∑ p : Coord r, if (p.1.2 : ℕ) = p.1.1 + 1 then vMat X x p.1.1 p.1.2 else 0) =
      ∑ ij ∈ Finset.univ.filter (IsInversionRoot (Fin.revPerm : Equiv.Perm (Fin r))),
        (if (ij.2 : ℕ) = ij.1 + 1 then conjMat X x ij.1 ij.2 else 0) := by
    rw [Finset.sum_subtype (Finset.univ.filter (IsInversionRoot (Fin.revPerm : Equiv.Perm (Fin r))))
      (p := IsInversionRoot (Fin.revPerm : Equiv.Perm (Fin r))) (by simp)]
    refine Finset.sum_congr rfl fun p _ => ?_
    split_ifs with h
    · exact vMat_adjacent X x h
    · rfl
  rw [hsub]
  apply Finset.sum_filter_of_ne
  intro ij _ hne
  split_ifs at hne with h
  · exact (isInversionRoot_revPerm_iff _ _).2 (by rw [Fin.lt_def]; omega)
  · exact absurd rfl hne

/-! ### Scalar multiples of the direction -/

theorem conjMat_smul (z : ℂ) (X : M) (x : Coord r → ℂ) :
    conjMat (z • X) x = z • conjMat X x := by
  simp [conjMat]

theorem suPart_smul (z : ℂ) (A : M) : suPart (z • A) = z • suPart A := by
  ext i j; simp only [suPart, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp

theorem vField_smul (z : ℂ) (X : M) (x : Coord r → ℂ) : vField (z • X) x = z • vField X x := by
  funext p
  simp [vField, coordsOf, vMat, conjMat_smul, suPart_smul]

theorem upperMat_smul (z : ℂ) (X : M) (x : Coord r → ℂ) :
    upperMat (z • X) x = z • upperMat X x := by
  simp [upperMat, conjMat_smul, suPart_smul, ← smul_sub]

theorem divTerm_smul (z : ℂ) (X : M) (x : Coord r → ℂ) :
    divTerm (z • X) x = z * divTerm X x := by
  rw [divTerm_eq, divTerm_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [conjMat_smul, Matrix.smul_apply, smul_eq_mul]
  ring

theorem adjSum_smul (z : ℂ) (v : Coord r → ℂ) : adjSum (z • v) = z * adjSum v := by
  simp only [adjSum, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_ite, mul_zero]

/-! ### The holomorphic and antiholomorphic parts of the multiplier -/

theorem re_sub_I_mul_re_I_mul (z : ℂ) :
    (z.re : ℂ) - Complex.I * ((Complex.I * z).re : ℂ) = z := by
  apply Complex.ext <;> simp

theorem re_add_I_mul_re_I_mul (z : ℂ) :
    (z.re : ℂ) + Complex.I * ((Complex.I * z).re : ℂ) = conj z := by
  apply Complex.ext <;> simp

theorem hol_scalar (a b z : ℂ) :
    (1 / 2 : ℂ) * ((2 * (z.re : ℂ) * a + Complex.I * b * (z.im : ℂ)) -
      Complex.I * (2 * ((Complex.I * z).re : ℂ) * a + Complex.I * b * ((Complex.I * z).im : ℂ))) =
      (a + b / 2) * z := by
  have h1 : (Complex.I * z).re = -z.im := by simp
  have h2 : (Complex.I * z).im = z.re := by simp
  rw [h1, h2]
  conv_rhs => rw [← Complex.re_add_im z]
  push_cast
  linear_combination (-(1 / 2) * b * (z.re : ℂ)) * Complex.I_sq

theorem anti_scalar (a b z : ℂ) :
    (1 / 2 : ℂ) * ((2 * (z.re : ℂ) * a + Complex.I * b * (z.im : ℂ)) +
      Complex.I * (2 * ((Complex.I * z).re : ℂ) * a + Complex.I * b * ((Complex.I * z).im : ℂ))) =
      (a - b / 2) * conj z := by
  have h1 : (Complex.I * z).re = -z.im := by simp
  have h2 : (Complex.I * z).im = z.re := by simp
  rw [h1, h2]
  have hc : conj z = (z.re : ℂ) - (z.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [hc]
  push_cast
  linear_combination ((1 / 2) * b * (z.re : ℂ)) * Complex.I_sq

theorem charDeriv_hol (k : Fin r → ℤ) (s : Fin r → ℂ) (U : M) :
    (1 / 2 : ℂ) * (charDeriv k s U - Complex.I * charDeriv k s (Complex.I • U)) =
      ∑ i : Fin r, (s i + (((r : ℂ) - 1) / 2 - ((i : ℕ) : ℂ)) + (k i : ℂ) / 2) * U i i := by
  unfold charDeriv
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  have := hol_scalar (s i + (((r : ℂ) - 1) / 2 - ((i : ℕ) : ℂ))) (k i : ℂ) (U i i)
  rw [← this]

theorem charDeriv_anti (k : Fin r → ℤ) (s : Fin r → ℂ) (U : M) :
    (1 / 2 : ℂ) * (charDeriv k s U + Complex.I * charDeriv k s (Complex.I • U)) =
      ∑ i : Fin r, (s i + (((r : ℂ) - 1) / 2 - ((i : ℕ) : ℂ)) - (k i : ℂ) / 2) * conj (U i i) := by
  unfold charDeriv
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.smul_apply, smul_eq_mul]
  have := anti_scalar (s i + (((r : ℂ) - 1) / 2 - ((i : ℕ) : ℂ))) (k i : ℂ) (U i i)
  rw [← this]

theorem upperMat_diag (X : M) (x : Coord r → ℂ) (i : Fin r) :
    upperMat X x i i = conjMat X x i.rev i.rev := by
  rw [upperMat_apply]
  simp [suPart]

theorem kappa_conj (j : Fin r) : conj (kappa j) = kappa j := by
  simp only [kappa, map_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> simp

/-- The holomorphic part of the multiplier along `X` is `tr(n X n⁻¹ (D_μ + 2πi f))`. -/
theorem qMul_hol (k : Fin r → ℤ) (s : Fin r → ℂ) (X : M) (x : Coord r → ℂ) :
    (1 / 2 : ℂ) * (qMul k s X x - Complex.I * qMul k s (Complex.I • X) x) =
      (conjMat X x * Amat k false s).trace := by
  have hT : (1 / 2 : ℂ) * (divR (vField X) x - Complex.I * divR (vField (Complex.I • X)) x) =
      divTerm X x := by
    rw [divR_vField, divR_vField, divTerm_smul]
    linear_combination re_sub_I_mul_re_I_mul (divTerm X x)
  have ha : (1 / 2 : ℂ) * (phaseRate (vField X x) - Complex.I * phaseRate (vField (Complex.I • X) x)) =
      -(twoPiI * adjSum (vField X x)) := by
    rw [vField_smul, phaseRate, phaseRate, adjSum_smul]
    unfold twoPiI
    push_cast
    linear_combination (-(2 * (Real.pi : ℂ) * Complex.I)) * re_sub_I_mul_re_I_mul (adjSum (vField X x))
  have hcd := charDeriv_hol k s (upperMat X x)
  rw [← upperMat_smul] at hcd
  unfold qMul
  have hsplit : (1 / 2 : ℂ) * ((charDeriv k s (upperMat X x) - divR (vField X) x -
      phaseRate (vField X x)) - Complex.I * (charDeriv k s (upperMat (Complex.I • X) x) -
        divR (vField (Complex.I • X)) x - phaseRate (vField (Complex.I • X) x))) =
      (1 / 2 : ℂ) * (charDeriv k s (upperMat X x) - Complex.I *
        charDeriv k s (upperMat (Complex.I • X) x)) -
      (1 / 2 : ℂ) * (divR (vField X) x - Complex.I * divR (vField (Complex.I • X)) x) -
      (1 / 2 : ℂ) * (phaseRate (vField X x) - Complex.I * phaseRate (vField (Complex.I • X) x)) := by
    ring
  rw [hsplit, hcd, hT, ha, trace_mul_Amat, ← adjSum_vField, divTerm_eq]
  simp only [upperMat_diag]
  have h1 : ∑ j : Fin r, muExp k false j s * conjMat X x j j =
      ∑ i : Fin r, muExp k false i.rev s * conjMat X x i.rev i.rev :=
    (Equiv.sum_comp Fin.revPerm (fun j => muExp k false j s * conjMat X x j j)).symm
  have h2 : ∑ j : Fin r, kappa j * conjMat X x j j =
      ∑ i : Fin r, kappa i.rev * conjMat X x i.rev i.rev :=
    (Equiv.sum_comp Fin.revPerm (fun j => kappa j * conjMat X x j j)).symm
  rw [h1, h2, sub_neg_eq_add, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [muExp, Fin.rev_rev, Bool.false_eq_true, ite_false]
  ring

/-- The antiholomorphic part of the multiplier along `X`. -/
theorem qMul_anti (k : Fin r → ℤ) (s : Fin r → ℂ) (X : M) (x : Coord r → ℂ) :
    (1 / 2 : ℂ) * (qMul k s X x + Complex.I * qMul k s (Complex.I • X) x) =
      ((conjMat X x).map conj * Amat k true s).trace := by
  have hT : (1 / 2 : ℂ) * (divR (vField X) x + Complex.I * divR (vField (Complex.I • X)) x) =
      conj (divTerm X x) := by
    rw [divR_vField, divR_vField, divTerm_smul]
    linear_combination re_add_I_mul_re_I_mul (divTerm X x)
  have ha : (1 / 2 : ℂ) * (phaseRate (vField X x) + Complex.I * phaseRate (vField (Complex.I • X) x)) =
      -(twoPiI * conj (adjSum (vField X x))) := by
    rw [vField_smul, phaseRate, phaseRate, adjSum_smul]
    unfold twoPiI
    push_cast
    linear_combination (-(2 * (Real.pi : ℂ) * Complex.I)) * re_add_I_mul_re_I_mul (adjSum (vField X x))
  have hcd := charDeriv_anti k s (upperMat X x)
  rw [← upperMat_smul] at hcd
  unfold qMul
  have hsplit : (1 / 2 : ℂ) * ((charDeriv k s (upperMat X x) - divR (vField X) x -
      phaseRate (vField X x)) + Complex.I * (charDeriv k s (upperMat (Complex.I • X) x) -
        divR (vField (Complex.I • X)) x - phaseRate (vField (Complex.I • X) x))) =
      (1 / 2 : ℂ) * (charDeriv k s (upperMat X x) + Complex.I *
        charDeriv k s (upperMat (Complex.I • X) x)) -
      (1 / 2 : ℂ) * (divR (vField X) x + Complex.I * divR (vField (Complex.I • X)) x) -
      (1 / 2 : ℂ) * (phaseRate (vField X x) + Complex.I * phaseRate (vField (Complex.I • X) x)) := by
    ring
  rw [hsplit, hcd, hT, ha, trace_mul_Amat, divTerm_eq, adjSum_vField]
  simp only [Matrix.map_apply, upperMat_diag, map_sum, map_mul, kappa_conj,
    apply_ite (starRingEnd ℂ), map_zero]
  have h1 : ∑ j : Fin r, muExp k true j s * conj (conjMat X x j j) =
      ∑ i : Fin r, muExp k true i.rev s * conj (conjMat X x i.rev i.rev) :=
    (Equiv.sum_comp Fin.revPerm (fun j => muExp k true j s * conj (conjMat X x j j))).symm
  have h2 : ∑ j : Fin r, kappa j * conj (conjMat X x j j) =
      ∑ i : Fin r, kappa i.rev * conj (conjMat X x i.rev i.rev) :=
    (Equiv.sum_comp Fin.revPerm (fun j => kappa j * conj (conjMat X x j j))).symm
  rw [h1, h2, sub_neg_eq_add, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [muExp, Fin.rev_rev, ite_true]
  ring

/-! ### The entries of `Q` -/

theorem evalMat_nInv_true (x : Coord r → ℂ) : evalMat x (nInv true) = (nInvMat x).map conj := by
  rw [nInvMat_eq]
  have hmap : ((∑ m ∈ Finset.range r, (1 - unipMat x) ^ m).map conj) =
      (starRingEnd ℂ).mapMatrix (∑ m ∈ Finset.range r, (1 - unipMat x) ^ m) := rfl
  rw [hmap, map_sum, nInv, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_pow, map_pow, nStrict, map_sub, map_one, map_sub, map_one, evalMat_nHat_true]
  rfl

theorem evalMat_Qmat_false (k : Fin r → ℤ) (s : Fin r → ℂ) (x : Coord r → ℂ) :
    evalMat x (Qmat k false s) = nInvMat x * Amat k false s * unipMat x := by
  rw [Qmat, map_mul, map_mul, evalMat_constMat, evalMat_nHat_false]
  rfl

theorem evalMat_Qmat_true (k : Fin r → ℤ) (s : Fin r → ℂ) (x : Coord r → ℂ) :
    evalMat x (Qmat k true s) = (nInvMat x).map conj * Amat k true s * (unipMat x).map conj := by
  rw [Qmat, map_mul, map_mul, evalMat_constMat, evalMat_nHat_true, evalMat_nInv_true]

theorem trace_single_conj_mul (b c : Fin r) (P A Q : M) :
    (P * Matrix.single b c (1 : ℂ) * Q * A).trace = (Q * A * P) c b := by
  have h : P * Matrix.single b c (1 : ℂ) * Q * A = P * (Matrix.single b c (1 : ℂ) * (Q * A)) := by
    simp only [Matrix.mul_assoc]
  rw [h, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.trace_single_mul, one_smul]

theorem qMul_hol_single (k : Fin r → ℤ) (s : Fin r → ℂ) (b c : Fin r) (x : Coord r → ℂ) :
    (1 / 2 : ℂ) * (qMul k s (Matrix.single b c 1) x -
      Complex.I * qMul k s (Complex.I • Matrix.single b c 1) x) = Qmat k false s c b x := by
  rw [qMul_hol, conjMat, trace_single_conj_mul,
    show Qmat k false s c b x = evalMat x (Qmat k false s) c b from rfl, evalMat_Qmat_false]

theorem conjMat_single_map_conj (b c : Fin r) (x : Coord r → ℂ) :
    (conjMat (Matrix.single b c (1 : ℂ)) x).map conj =
      (unipMat x).map conj * Matrix.single b c (1 : ℂ) * (nInvMat x).map conj := by
  have h : (conjMat (Matrix.single b c (1 : ℂ)) x).map conj =
      (starRingEnd ℂ).mapMatrix (conjMat (Matrix.single b c (1 : ℂ)) x) := rfl
  have hs : (starRingEnd ℂ).mapMatrix (Matrix.single b c (1 : ℂ)) = Matrix.single b c (1 : ℂ) := by
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.single_apply]
    split_ifs <;> simp
  rw [h, conjMat, map_mul, map_mul, hs]
  rfl

theorem qMul_anti_single (k : Fin r → ℤ) (s : Fin r → ℂ) (b c : Fin r) (x : Coord r → ℂ) :
    (1 / 2 : ℂ) * (qMul k s (Matrix.single b c 1) x +
      Complex.I * qMul k s (Complex.I • Matrix.single b c 1) x) = Qmat k true s c b x := by
  rw [qMul_anti, conjMat_single_map_conj, trace_single_conj_mul,
    show Qmat k true s c b x = evalMat x (Qmat k true s) c b from rfl, evalMat_Qmat_true]

/-! ### The weight induction -/

theorem isWMat_constMat_Amat (k : Fin r → ℤ) (ε : Bool) (s : Fin r → ℂ) :
    IsWMat 1 (constMat (Amat k ε s)) := by
  apply isWMat_constMat
  intro a b h
  simp only [Amat, Matrix.add_apply, Matrix.smul_apply, subdiag, smul_eq_mul]
  have hab : a ≠ b := by intro e; subst e; omega
  have hab' : ¬ ((a : ℕ) = b + 1) := by omega
  simp [Matrix.diagonal_apply_ne _ hab, hab']

theorem isWMat_Qmat (k : Fin r → ℤ) (ε : Bool) (s : Fin r → ℂ) : IsWMat 1 (Qmat k ε s) := by
  have h := ((isWMat_nInv ε).mul (isWMat_constMat_Amat k ε s)).mul (isWMat_nHat ε)
  simp only [zero_add, add_zero] at h
  exact h

theorem row_Qmat (k : Fin r → ℤ) (ε : Bool) (s : Fin r → ℂ) (a a' b : Fin r)
    (h : (a' : ℕ) + 1 = a) :
    ∑ j, nHat ε a j * Qmat k ε s j b = muExp k ε a s • nHat ε a b + twoPiI • nHat ε a' b := by
  have hmat : nHat ε * Qmat k ε s = constMat (Amat k ε s) * nHat ε := by
    rw [Qmat, ← Matrix.mul_assoc, ← Matrix.mul_assoc, nHat_mul_nInv, Matrix.one_mul]
  have h1 : ∑ j, nHat ε a j * Qmat k ε s j b =
      ((nHat ε * Qmat k ε s : Matrix (Fin r) (Fin r) (PolyFun r)) a b) := rfl
  rw [h1, hmat, Matrix.mul_apply]
  have hsplit : ∀ j : Fin r, constMat (Amat k ε s) a j * nHat ε j b =
      (if a = j then muExp k ε a s • nHat ε j b else 0) +
        (if (a : ℕ) = j + 1 then twoPiI • nHat ε j b else 0) := by
    intro j
    funext x
    simp only [constMat, Matrix.map_apply, Amat, Matrix.add_apply, Matrix.smul_apply, subdiag,
      Pi.mul_apply, Pi.add_apply, smul_eq_mul, Matrix.diagonal_apply]
    split_ifs <;> simp_all
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  congr 1
  rw [Finset.sum_eq_single a']
  · simp [h]
  · intro j _ hj
    rw [ite_eq_right]
    intro hj'
    apply hj; ext; omega
  · simp

/-! ### Every polynomial weight is reachable -/

section Reach

variable {n : ℕ}

/-- The derivative term of the induction: the holomorphic (`ε = false`) or antiholomorphic
(`ε = true`) part of the derivative of `m` along the field of `E_{bc}`. -/
def dTerm (ε : Bool) (b c : Fin (n + 1)) (m : PolyFun (n + 1)) : PolyFun (n + 1) :=
  fun x => (1 / 2 : ℂ) * (fderiv ℝ m x (vField (Matrix.single b c 1) x) +
    (if ε then 1 else -1) * Complex.I * fderiv ℝ m x (vField (Complex.I • Matrix.single b c 1) x))

theorem dTerm_mem (ε : Bool) (b c : Fin (n + 1)) (W : ℤ) {m : PolyFun (n + 1)}
    (hm : m ∈ wS (n + 1) W) : dTerm ε b c m ∈ wS (n + 1) (W + ((b : ℤ) - c)) := by
  have hX := isWMat_constMat_single (r := n + 1) (b := b) (k := c)
  have h1 := fieldDeriv_mem_weightSpace (coordHt (r := n + 1)) (vField (Matrix.single b c 1))
    ((b : ℤ) - c) (fun e => vField_mem_wS hX e) hm
  have h2 := fieldDeriv_mem_weightSpace (coordHt (r := n + 1))
    (vField (Complex.I • Matrix.single b c 1)) ((b : ℤ) - c) (fun e => by
      have := (wS (n + 1) _).smul_mem Complex.I (vField_mem_wS hX e)
      convert this using 1
      funext x
      rw [vField_smul]; rfl) hm
  have h := (wS (n + 1) _).smul_mem (1 / 2 : ℂ)
    ((wS (n + 1) _).add_mem h1 ((wS (n + 1) _).smul_mem ((if ε then 1 else -1) * Complex.I) h2))
  convert h using 1
  funext x
  simp only [dTerm, fieldDeriv, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_assoc]

/-- The data of the weight induction for the reachable families. -/
def kazhdanData (k : Fin (n + 1) → ℤ) : KazhdanData (n + 1) (Fin (n + 1) → ℂ) where
  R := {f | Reachable k f}
  Good := Differentiable ℂ
  good_const a := differentiable_const a
  zero_mem := Reachable.zero
  one_mem := Reachable.one
  add_mem f g hf hg := Reachable.add hf hg
  smul_mem c hc f hf := Reachable.smul hf hc
  Q ε s := Qmat k ε s
  isWMat_Q ε s := isWMat_Qmat k ε s
  μ ε a s := muExp k ε a s
  good_μ ε a := differentiable_muExp k ε a
  c _ := twoPiI
  c_ne_zero _ := twoPiI_ne_zero
  row ε s a a' b h := row_Qmat k ε s a a' b h
  D ε b c m := dTerm ε b c m
  D_mem ε b c W m hm := dTerm_mem ε b c W hm
  step ε c b m _ hR := by
    have hδ : ((n + 1 : ℕ) : ℤ) ≤ ((n + 1 : ℕ) : ℤ) + 1 := by omega
    have h1 := Reachable.step (k := k) hR (δ := n + 1) (X := Matrix.single b c 1)
      (isWMat_constMat_of_le _ hδ)
    have h2 := Reachable.step (k := k) hR (δ := n + 1) (X := Complex.I • Matrix.single b c 1)
      (isWMat_constMat_of_le _ hδ)
    have h := Reachable.add (Reachable.smul h1 (differentiable_const (1 / 2 : ℂ)))
      (Reachable.smul h2 (differentiable_const ((if ε then 1 else -1) * (1 / 2 : ℂ) * Complex.I)))
    refine Reachable.congr h ?_
    funext s x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.mul_apply, dTerm]
    cases ε
    · rw [← qMul_hol_single k s b c x]
      simp only [Bool.false_eq_true, ite_false]
      ring
    · rw [← qMul_anti_single k s b c x]
      simp only [ite_true]
      ring

/-- **Every polynomial weight is reachable.** -/
theorem reachable_of_mem_polySpace (k : Fin (n + 1) → ℤ) {p : PolyFun (n + 1)}
    (hp : p ∈ polySpace (coordHt (r := n + 1))) : Reachable k fun _ => p :=
  (kazhdanData k).mem_of_mem_polySpace hp

end Reach

end Langlands.KazhdanPatterson.SeminormBound
