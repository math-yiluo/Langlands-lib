import Langlands.Representation.Archimedean.MatrixRadialRationalSymbol
import Mathlib.Algebra.MvPolynomial.Equiv

/-! # The polynomial symbol of the normalized radial recursion -/

noncomputable section

open Finset MvPolynomial

namespace Langlands.Archimedean

variable {n : ℕ} (k : Type*) [Field k]

private def orderedRootPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 ≠ p.2

/-- Product of the ordered distinct Cartan differences. -/
def matrixRadialRootProduct {R : Type*} [CommRing R] (n : ℕ) : MvPolynomial (Fin n) R :=
  ∏ p ∈ orderedRootPairs n, (X p.1 - X p.2)

/-- The product with the indicated difference omitted, extended by zero on the diagonal. -/
def matrixRadialRootCofactor {R : Type*} [CommRing R] (i j : Fin n) : MvPolynomial (Fin n) R :=
  if i = j then 0 else ∏ p ∈ (orderedRootPairs n).erase (i, j), (X p.1 - X p.2)

theorem matrixRadialRootCofactor_mul {R : Type*} [CommRing R] {i j : Fin n} (h : i ≠ j) :
    (X i - X j) * (matrixRadialRootCofactor i j : MvPolynomial (Fin n) R) =
      matrixRadialRootProduct n := by
  have hm : (i, j) ∈ orderedRootPairs n := mem_filter.mpr ⟨mem_univ _, h⟩
  simpa only [matrixRadialRootCofactor, ite_eq_right h, matrixRadialRootProduct] using
    (orderedRootPairs n).mul_prod_erase
      (fun p => (X p.1 - X p.2 : MvPolynomial (Fin n) R)) hm

theorem map_matrixRadialRootProduct {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    map f (matrixRadialRootProduct n) = matrixRadialRootProduct n := by
  simp only [matrixRadialRootProduct, map_prod, map_sub, map_X]

local notation "YPoly" => MvPolynomial (Fin n) k
local notation "XYPoly" => MvPolynomial (Fin n) (MvPolynomial (Fin n) k)
local notation "F₀" => MatrixRadialSpectralField (n := n) k
local notation "K₀" => MatrixRadialRationalField (n := n) k
local notation "Δ" => (matrixRadialRootProduct n : XYPoly)

/-- The numerator after clearing the \(r\)-th power of the ordered root product. -/
def matrixRadialNumerator : ℕ → Fin n → XYPoly
  | 0, _ => 1
  | r + 1, i =>
      Δ * (mvPolynomialEuler i (matrixRadialNumerator r i) + C (X i) * matrixRadialNumerator r i) -
        (r : XYPoly) * mvPolynomialEuler i Δ * matrixRadialNumerator r i -
        ∑ j, X i * matrixRadialRootCofactor i j * matrixRadialNumerator r j

private def mapSpectralConstants : XYPoly →+* MvPolynomial (Fin n) F₀ :=
  map (algebraMap YPoly F₀)

private def liftNumerator : XYPoly →+* K₀ :=
  (algebraMap (MvPolynomial (Fin n) F₀) K₀).comp (mapSpectralConstants (n := n) k)

private theorem liftNumerator_X (i : Fin n) :
    liftNumerator k (X i) = matrixRadialRationalCoordinate k i := by
  simp [liftNumerator, mapSpectralConstants, matrixRadialRationalCoordinate]

private theorem liftNumerator_C (p : YPoly) :
    liftNumerator k (C p) = algebraMap F₀ K₀ (algebraMap YPoly F₀ p) := by
  simp only [liftNumerator, mapSpectralConstants, RingHom.comp_apply, map_C]
  exact (IsScalarTower.algebraMap_apply F₀ (MvPolynomial (Fin n) F₀) K₀ _).symm

private theorem liftNumerator_euler (i : Fin n) (p : XYPoly) :
    liftNumerator k (mvPolynomialEuler i p) = fractionEuler i (liftNumerator k p) := by
  simp only [liftNumerator, RingHom.comp_apply, fractionEuler_algebraMap]
  congr 1
  ext e
  simp only [mapSpectralConstants, coeff_map, mvPolynomialEuler_coeff, map_mul, map_natCast]

private theorem liftNumerator_root (i j : Fin n) :
    liftNumerator k (X i * matrixRadialRootCofactor i j) =
      liftNumerator k Δ * matrixRadialLaxRoot (matrixRadialRationalCoordinate k) i j := by
  by_cases hij : i = j
  · subst j
    simp [matrixRadialRootCofactor]
  have h := congrArg (liftNumerator k) (matrixRadialRootCofactor_mul (R := YPoly) hij)
  simp only [map_sub, map_mul, liftNumerator_X] at h
  let a := matrixRadialRationalCoordinate (n := n) k
  have ha : Function.Injective a :=
    (IsFractionRing.injective (MvPolynomial (Fin n) F₀) K₀).comp X_injective
  rw [matrixRadialLaxRoot, ← mul_div_assoc]
  apply (eq_div_iff (sub_ne_zero.mpr fun h => hij (ha h))).mpr
  rw [map_mul, liftNumerator_X, ← h]
  ring

private theorem leibniz_weighted_pow {F K : Type*} [Field F] [Field K] [Algebra F K]
    (D : Derivation F K K) (d v : K) (r : ℕ) :
    d * D (d ^ r * v) = (r : K) * D d * (d ^ r * v) + d ^ (r + 1) * D v := by
  cases r with
  | zero => simp
  | succ r =>
    rw [D.leibniz, D.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.cast_succ, Nat.succ_sub_one, pow_succ]
    ring

private theorem liftNumerator_recursion (r : ℕ) (i : Fin n) :
    liftNumerator k (matrixRadialNumerator k r i) = liftNumerator k Δ ^ r *
      (matrixRadialLaxStep (matrixRadialRationalCoordinate k) (matrixRadialShiftedEuler k) ^ r)
        (fun _ => 1) i := by
  induction r generalizing i with
  | zero => simp [matrixRadialNumerator]
  | succ r ih =>
    let d := liftNumerator k Δ
    let a := matrixRadialRationalCoordinate (n := n) k
    let P := matrixRadialShiftedEuler (n := n) k
    let L := matrixRadialLaxStep a P
    let v := (L ^ r) (fun _ => 1)
    have hv (j : Fin n) : liftNumerator k (matrixRadialNumerator k r j) = d ^ r * v j :=
      ih j
    have hsum : liftNumerator k (∑ j, X i * matrixRadialRootCofactor i j *
        matrixRadialNumerator k r j) = d ^ (r + 1) * ∑ j, matrixRadialLaxRoot a i j * v j := by
      simp only [map_sum, mul_sum]
      apply sum_congr rfl
      intro j _
      rw [map_mul, liftNumerator_root, hv j]
      change (d * _) * (d ^ r * _) = _
      rw [pow_succ]
      ring
    change liftNumerator k (matrixRadialNumerator k (r + 1) i) =
      d ^ (r + 1) * (L ^ (r + 1)) (fun _ => 1) i
    have hstep : (L ^ (r + 1)) (fun _ => 1) i =
        P i (v i) - ∑ j, matrixRadialLaxRoot a i j * v j := by
      rw [pow_succ', Module.End.mul_apply]
      exact matrixRadialLaxStep_apply a P v i
    rw [hstep, matrixRadialNumerator, map_sub, hsum]
    simp only [map_sub, map_mul, map_add, liftNumerator_euler, liftNumerator_C, hv, map_natCast]
    change d * (fractionEuler i (d ^ r * v i) +
      algebraMap F₀ K₀ (matrixRadialSpectralCoordinate k i) * (d ^ r * v i)) -
      (r : K₀) * fractionEuler i d * (d ^ r * v i) -
      d ^ (r + 1) * (∑ j, matrixRadialLaxRoot a i j * v j) =
      d ^ (r + 1) * (P i (v i) - ∑ j, matrixRadialLaxRoot a i j * v j)
    rw [mul_add, leibniz_weighted_pow, matrixRadialShiftedEuler_apply, Algebra.smul_def,
      pow_succ]
    ring

private def radialEvaluationPoint : Fin n → k := fun i => (i.val : k)

private theorem radialEvaluationPoint_injective [CharZero k] :
    Function.Injective (radialEvaluationPoint (n := n) k) :=
  fun _ _ h => Fin.ext (Nat.cast_injective h)

private def radialEvaluationDenominator : k :=
  eval (radialEvaluationPoint (n := n) k) (matrixRadialRootProduct n)

private theorem radialEvaluationDenominator_ne_zero [CharZero k] :
    radialEvaluationDenominator (n := n) k ≠ 0 := by
  simp only [radialEvaluationDenominator, matrixRadialRootProduct, map_prod, map_sub, eval_X]
  apply prod_ne_zero_iff.mpr
  intro p hp
  exact sub_ne_zero.mpr fun h => (mem_filter.mp hp).2 (radialEvaluationPoint_injective k h)

/-- The polynomial obtained by evaluating the cleared symbol at the distinct values \(0,\ldots,n-1\)
of the Cartan variables and dividing by the evaluated denominator. -/
def matrixRadialPolynomialSymbol (r : ℕ) : YPoly :=
  C ((radialEvaluationDenominator (n := n) k ^ r)⁻¹) *
    eval (C ∘ radialEvaluationPoint (n := n) k) (∑ i, matrixRadialNumerator k r i)

private theorem eval_rootProduct :
    eval (C ∘ radialEvaluationPoint (n := n) k) Δ = C (radialEvaluationDenominator (n := n) k) := by
  simp only [matrixRadialRootProduct, radialEvaluationDenominator, map_prod, map_sub,
    eval_X, Function.comp_apply]

/-- Over a characteristic-zero field, the sum of the cleared numerators equals the
root product to the power \(r\) times the polynomial symbol, viewed as a constant
in the Cartan variables. -/
def MatrixRadialPolynomialSymbolStatement [CharZero k] : Prop :=
  ∀ r : ℕ, (∑ i, matrixRadialNumerator k (n := n) r i) =
    Δ ^ r * C (matrixRadialPolynomialSymbol (n := n) k r)

set_option maxHeartbeats 600000 in
theorem matrixRadialPolynomialSymbol_identity [CharZero k] :
    MatrixRadialPolynomialSymbolStatement (n := n) k := by
  intro r
  let a := matrixRadialRationalCoordinate (n := n) k
  let P := matrixRadialShiftedEuler (n := n) k
  let s := ∑ i, matrixRadialNumerator k (n := n) r i
  let B := mapSpectralConstants (n := n) k
  let ψ := algebraMap YPoly F₀
  obtain ⟨c, hc⟩ := matrixRadialRationalSymbol (n := n) k r
  have hs : B s = (B Δ) ^ r * C c := by
    apply IsFractionRing.injective (MvPolynomial (Fin n) F₀) K₀
    change liftNumerator k s = _
    have hs' : liftNumerator k s =
        liftNumerator k Δ ^ r * matrixRadialLaxPowerSum a P r 1 := by
      simp only [s, map_sum, liftNumerator_recursion, matrixRadialLaxPowerSum, mul_sum, a, P]
    rw [hs', hc, map_mul, map_pow]
    rfl
  let u : Fin n → YPoly := C ∘ radialEvaluationPoint (n := n) k
  have heval (q : XYPoly) : eval (ψ ∘ u) (B q) = ψ (eval u q) := by
    change eval (ψ ∘ u) (map ψ q) = ψ (eval u q)
    rw [eval_map, eval₂_comp]
  have hsc : ψ (eval u s) = ψ (C (radialEvaluationDenominator (n := n) k ^ r)) * c := by
    simpa only [map_mul, map_pow, eval_C, heval, u, eval_rootProduct] using
      congrArg (eval (ψ ∘ u)) hs
  have hqc : ψ (matrixRadialPolynomialSymbol (n := n) k r) = c := by
    rw [matrixRadialPolynomialSymbol, map_mul, hsc, ← mul_assoc, ← map_mul, ← map_mul,
      inv_mul_cancel₀ (pow_ne_zero _ (radialEvaluationDenominator_ne_zero k)), map_one,
      map_one, one_mul]
  apply MvPolynomial.map_injective ψ (IsFractionRing.injective YPoly F₀)
  change B s = B (Δ ^ r * C (matrixRadialPolynomialSymbol k r))
  rw [hs, map_mul, map_pow]
  change (B Δ) ^ r * C c = (B Δ) ^ r * map ψ (C (matrixRadialPolynomialSymbol k r))
  rw [map_C, hqc]

private abbrev swapVariables := MvPolynomial.commAlgEquiv k (Fin n) (Fin n)

private theorem coeff_swapVariables (p : XYPoly) (e d : Fin n →₀ ℕ) :
    ((swapVariables (n := n) k p).coeff e).coeff d = (p.coeff d).coeff e := by
  have hc (q : AddMonoidAlgebra k ((Fin n →₀ ℕ) × (Fin n →₀ ℕ))) :
      ((AddMonoidAlgebra.curryAlgEquiv k q).coeff e).coeff d = q.coeff (e, d) := rfl
  simp only [swapVariables, MvPolynomial.commAlgEquiv, AddMonoidAlgebra.commAlgEquiv,
    AlgEquiv.trans_apply, hc, AddMonoidAlgebra.coeff_domCongr]
  rfl

private abbrev spectralDegree (p : XYPoly) : ℕ := (swapVariables (n := n) k p).totalDegree

private theorem spectralDegree_euler (i : Fin n) (p : XYPoly) :
    spectralDegree k (mvPolynomialEuler i p) ≤ spectralDegree k p := by
  apply totalDegree_le_of_support_subset
  intro e he
  rw [mem_support_iff] at he ⊢
  intro hz
  apply he
  ext d
  rw [coeff_swapVariables, mvPolynomialEuler_coeff, ← map_natCast C, coeff_C_mul,
    ← coeff_swapVariables, hz]
  simp

private theorem spectralDegree_mul_le {p q : XYPoly} {u v : ℕ}
    (hp : spectralDegree k p ≤ u) (hq : spectralDegree k q ≤ v) :
    spectralDegree k (p * q) ≤ u + v := by
  simpa only [spectralDegree, map_mul] using (totalDegree_mul _ _).trans (Nat.add_le_add hp hq)

private theorem spectralDegree_add_le {p q : XYPoly} {u : ℕ}
    (hp : spectralDegree k p ≤ u) (hq : spectralDegree k q ≤ u) :
    spectralDegree k (p + q) ≤ u := by
  simpa only [spectralDegree, map_add] using (totalDegree_add _ _).trans (max_le hp hq)

private theorem spectralDegree_sub_le {p q : XYPoly} {u : ℕ}
    (hp : spectralDegree k p ≤ u) (hq : spectralDegree k q ≤ u) :
    spectralDegree k (p - q) ≤ u := by
  simpa only [spectralDegree, map_sub] using (totalDegree_sub _ _).trans (max_le hp hq)

private theorem swapVariables_rootProduct :
    swapVariables (n := n) k Δ = C (matrixRadialRootProduct n : YPoly) := by
  simp only [matrixRadialRootProduct, swapVariables, map_prod, map_sub, commAlgEquiv_X]

private theorem spectralDegree_rootCofactor (i j : Fin n) :
    spectralDegree k (matrixRadialRootCofactor i j) = 0 := by
  have h : swapVariables (n := n) k (matrixRadialRootCofactor i j) =
      C (matrixRadialRootCofactor i j : YPoly) := by
    by_cases hij : i = j <;>
      simp only [matrixRadialRootCofactor, hij, ite_true, ite_false, map_zero,
        swapVariables, map_prod, map_sub, commAlgEquiv_X]
  rw [spectralDegree, h, totalDegree_C]

private theorem spectralDegree_rootProduct : spectralDegree k Δ = 0 := by
  rw [spectralDegree, swapVariables_rootProduct, totalDegree_C]

private theorem spectralDegree_leading (r : ℕ) (i : Fin n) :
    spectralDegree k (Δ ^ r * C ((X i : YPoly) ^ r)) ≤ r := by
  apply (spectralDegree_mul_le k (u := 0) (v := r) ?_ ?_).trans_eq (Nat.zero_add _)
  · change (swapVariables (n := n) k (Δ ^ r)).totalDegree ≤ 0
    rw [map_pow, swapVariables_rootProduct, ← map_pow C, totalDegree_C]
  · simp only [spectralDegree, map_pow, swapVariables, commAlgEquiv_C_X, totalDegree_X_pow,
      le_refl]

set_option maxHeartbeats 600000 in
private theorem numerator_degree (r : ℕ) (i : Fin n) :
    spectralDegree k (matrixRadialNumerator k r i) ≤ r ∧
      spectralDegree k (matrixRadialNumerator k r i - Δ ^ r * C ((X i : YPoly) ^ r)) ≤
        r - 1 := by
  induction r generalizing i with
  | zero => simp [spectralDegree, matrixRadialNumerator]
  | succ r ih =>
    let R := matrixRadialNumerator (n := n) k r
    let t := fun j : Fin n => Δ ^ r * C ((X j : YPoly) ^ r)
    have hR (j : Fin n) : spectralDegree k (R j) ≤ r := (ih j).1
    have hroot (j : Fin n) : spectralDegree k (X i * matrixRadialRootCofactor i j * R j) ≤ r := by
      have hX : spectralDegree k (X i : XYPoly) ≤ 0 := by
        simp only [spectralDegree, swapVariables, commAlgEquiv_X, totalDegree_C, le_refl]
      have hcoef := spectralDegree_mul_le k hX (spectralDegree_rootCofactor k i j).le
      simpa only [Nat.zero_add] using spectralDegree_mul_le k hcoef (hR j)
    have hsum : spectralDegree k (∑ j, X i * matrixRadialRootCofactor i j * R j) ≤ r := by
      simp only [spectralDegree, map_sum]
      exact totalDegree_finsetSum_le fun j _ => hroot j
    have hEuler := spectralDegree_mul_le k (spectralDegree_rootProduct (n := n) k).le
      ((spectralDegree_euler k i (R i)).trans (hR i))
    have hc : spectralDegree k (r : XYPoly) ≤ 0 := by
      change (swapVariables (n := n) k (r : XYPoly)).totalDegree ≤ 0
      rw [map_natCast, ← map_natCast (C : YPoly →+* XYPoly), totalDegree_C]
    have hEulerΔ : spectralDegree k ((r : XYPoly) * mvPolynomialEuler i Δ * R i) ≤ r := by
      have h := spectralDegree_mul_le k hc
        ((spectralDegree_euler k i Δ).trans_eq (spectralDegree_rootProduct k))
      simpa only [Nat.zero_add] using spectralDegree_mul_le k h (hR i)
    have hshift : spectralDegree k (Δ * C (X i) * (R i - t i)) ≤ r := by
      cases r with
      | zero => simp [R, t, matrixRadialNumerator, spectralDegree]
      | succ r =>
        have hY : spectralDegree k (C (X i) : XYPoly) ≤ 1 := by
          simp only [spectralDegree, swapVariables, commAlgEquiv_C_X, totalDegree_X, le_refl]
        have h := spectralDegree_mul_le k
          (spectralDegree_mul_le k (spectralDegree_rootProduct (n := n) k).le hY) (ih i).2
        exact h.trans (by omega)
    let T := Δ ^ (r + 1) * C ((X i : YPoly) ^ (r + 1))
    have herr : matrixRadialNumerator k (r + 1) i - T =
        Δ * mvPolynomialEuler i (R i) - (r : XYPoly) * mvPolynomialEuler i Δ * R i -
          (∑ j, X i * matrixRadialRootCofactor i j * R j) + Δ * C (X i) * (R i - t i) := by
      rw [matrixRadialNumerator]
      simp only [T, t, R, pow_succ, map_mul]
      ring
    have herror : spectralDegree k (matrixRadialNumerator k (r + 1) i - T) ≤ r := by
      rw [herr]
      exact spectralDegree_add_le k
        (spectralDegree_sub_le k (spectralDegree_sub_le k (by simpa only [Nat.zero_add] using hEuler)
          hEulerΔ) hsum) hshift
    refine ⟨?_, herror⟩
    have h := spectralDegree_add_le k (herror.trans (Nat.le_succ _))
      (spectralDegree_leading k (r + 1) i)
    rwa [sub_add_cancel] at h

/-- In degree \(r+1\), the highest homogeneous part of the polynomial symbol is the
power sum \(\sum_i Y_i^{r+1}\). -/
theorem matrixRadialPolynomialSymbol_topDegree [CharZero k] (r : ℕ) :
    (matrixRadialPolynomialSymbol (n := n) k (r + 1) -
      ∑ i : Fin n, (X i : YPoly) ^ (r + 1)).totalDegree ≤ r := by
  let d : YPoly := matrixRadialRootProduct n
  have hd : d ≠ 0 := by
    intro h
    apply radialEvaluationDenominator_ne_zero (n := n) k
    change eval (radialEvaluationPoint k) d = 0
    rw [h, map_zero]
  let q := matrixRadialPolynomialSymbol (n := n) k (r + 1) -
    ∑ i : Fin n, (X i : YPoly) ^ (r + 1)
  let p := ∑ i : Fin n, (matrixRadialNumerator k (r + 1) i -
    Δ ^ (r + 1) * C ((X i : YPoly) ^ (r + 1)))
  have hp : spectralDegree k p ≤ r := by
    simp only [p, spectralDegree, map_sum]
    exact totalDegree_finsetSum_le fun i _ => (numerator_degree k (r + 1) i).2
  have hq : p = Δ ^ (r + 1) * C q := by
    dsimp only [p]
    rw [sum_sub_distrib, matrixRadialPolynomialSymbol_identity k (r + 1), ← mul_sum,
      ← map_sum C, ← mul_sub, ← map_sub]
  have hswap : swapVariables (n := n) k p = C (d ^ (r + 1)) * map C q := by
    rw [hq, map_mul, map_pow, swapVariables_rootProduct, ← map_pow C, commAlgEquiv_C]
  have hsupport : q.support = (swapVariables (n := n) k p).support := by
    ext e
    have hd' : d ^ (r + 1) ≠ 0 := pow_ne_zero _ hd
    simp only [mem_support_iff, hswap, coeff_C_mul, coeff_map, mul_ne_zero_iff, C_ne_zero]
    exact ⟨fun h => ⟨hd', h⟩, And.right⟩
  change q.totalDegree ≤ r
  rw [totalDegree, hsupport]
  exact hp

end Langlands.Archimedean
