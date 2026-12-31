import Langlands.Stabilization.Global.HeckeFrobeniusBlocks

/-! # Duality on standard summands and on unramified block sums -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open scoped Classical NumberField Matrix
open Filter Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL

namespace Langlands.Stabilization.Global
open HeckeFrobeniusBlocks
universe u
namespace HeckeDualBlocks

/-- Reversal normalized to make the reciprocal polynomial monic
on monic polynomials with nonzero constant term. -/
def reciprocal : Polynomial ℂ →* Polynomial ℂ where
  toFun p := Polynomial.C (p.coeff 0)⁻¹ * p.reverse
  map_one' := by simpa using Polynomial.reverse_C (1 : ℂ)
  map_mul' p q := by
    rw [Polynomial.mul_coeff_zero, mul_inv, map_mul, Polynomial.reverse_mul_of_domain]
    ring

variable {n m : ℕ}

theorem inverse (M : Matrix (Fin n) (Fin n) ℂ) (hM : IsUnit M) :
    (M⁻¹).charpoly = reciprocal M.charpoly := by
  change _ = Polynomial.C (M.charpoly.coeff 0)⁻¹ * M.charpoly.reverse
  rw [Matrix.charpoly_inv _ hM, ← Matrix.reverse_charpoly, Ring.inverse_eq_inv',
    Matrix.det_eq_sign_charpoly_coeff, mul_inv, ← inv_pow, inv_neg, inv_one,
    map_mul, map_pow, map_neg, map_one, ← mul_assoc, ← mul_pow]
  simp

def Opposite (M N : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  IsUnit M ∧ ∃ g : ComplexGL n, N = g.val * (M⁻¹)ᵀ * g.val⁻¹

theorem Opposite.polynomial {M N : Matrix (Fin n) (Fin n) ℂ} (h : Opposite M N) :
    N.charpoly = reciprocal M.charpoly := by
  obtain ⟨hM, g, rfl⟩ := h
  rw [Matrix.charpoly_units_conj, Matrix.charpoly_transpose, inverse _ hM]

theorem Opposite.scale {M N : Matrix (Fin n) (Fin n) ℂ} (h : Opposite M N)
    (z : ℂ) (hz : z ≠ 0) : Opposite (z • M) (z⁻¹ • N) := by
  obtain ⟨hM, g, rfl⟩ := h
  have hd := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have h : (z • M)⁻¹ = z⁻¹ • M⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [smul_mul_assoc, mul_smul_comm, Matrix.nonsing_inv_mul _ hd, smul_smul,
      inv_mul_cancel₀ hz, one_smul]
  refine ⟨(Matrix.isUnit_iff_isUnit_det _).mpr ?_, g, ?_⟩
  · rw [Matrix.det_smul]
    exact ((isUnit_iff_ne_zero.mpr hz).pow _).mul hd
  · rw [h, Matrix.transpose_smul, mul_smul_comm, smul_mul_assoc]

private theorem shifts (n : ℕ+) :
    exponents n = (List.range n).map (fun j : ℕ => ((n : ℕ) - (1 : ℚ)) / 2 - (j : ℚ)) := by
  rw [exponents, bind_pure_comp]
  change List.map _ (List.map (fun j : ℕ => (j : ℚ)) (List.range n)) = _
  rw [List.map_map]
  rfl

theorem negative (d : ℕ+) : (exponents d).map Neg.neg = (exponents d).reverse := by
  rw [shifts]
  apply List.ext_getElem
  · simp
  intro i hi hj
  simp only [List.length_map, List.length_range] at hi
  simp only [List.getElem_map, List.getElem_range, List.getElem_reverse, List.length_map,
    List.length_range]
  rw [Nat.cast_sub (by omega), Nat.cast_sub d.pos, Nat.cast_one]
  ring

def shifted (q : ℕ) (M : Matrix (Fin n) (Fin n) ℂ) (e : ℚ) : Polynomial ℂ :=
  Matrix.charpoly (((Real.rpow q (-(e : ℝ)) : ℝ) : ℂ) • M)

theorem shifted_opposite {M N : Matrix (Fin n) (Fin n) ℂ} (h : Opposite M N)
    {q : ℕ} (hq : 0 < q) (e : ℚ) :
    shifted q N (-e) = reciprocal (shifted q M e) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have hz : (Real.rpow q (-(e : ℝ)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hq' _).ne'
  unfold shifted
  have hr : Real.rpow q (- -(e : ℝ)) = (Real.rpow q (-(e : ℝ)))⁻¹ :=
    Real.rpow_neg hq'.le _
  rw [Rat.cast_neg, hr, Complex.ofReal_inv]
  exact (h.scale _ hz).polynomial

theorem product {M N : Matrix (Fin n) (Fin n) ℂ} (h : Opposite M N)
    {q : ℕ} (hq : 0 < q) (d : ℕ+) :
    ((exponents d).map (shifted q N)).prod =
      reciprocal ((exponents d).map (shifted q M)).prod := by
  rw [← List.prod_reverse, ← List.map_reverse, ← negative, List.map_map,
    map_list_prod, List.map_map]
  exact congrArg List.prod (congrArg (fun f => List.map f (exponents d))
    (funext (shifted_opposite h hq)))

private theorem columns (j : Fin n ↪ Fin m) (M : Matrix (Fin m) (Fin m) ℂ)
    (h : ∀ i, i ∉ Set.range j → ∀ k, M i (j k) = 0) :
    M * cols j = cols j * M.submatrix j j := by
  ext i k
  rw [right_cols]
  by_cases hi : i ∈ Set.range j
  · obtain ⟨a, rfl⟩ := hi
    rw [left_cols]
    rfl
  · have he : ∀ a, i ≠ j a := fun a e => hi ⟨a, e.symm⟩
    simp [h i hi k, Matrix.mul_apply, cols, he]

variable {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
  [Algebra F E] {A : CuspidalData.{u}} {X : HeckeStage F}
  (Φ : HeckeParameter X E A n) {v : FinitePlace F}

def standard (hv : v ∉ X.U.bad) (w : FinitePlacesAbove E v)
    (x : FrobeniusLift (X.U.L v).toMatrixLGroup) :=
  let j := Φ.std.index v hv w
  (x.val.val ^ w.val.asIdeal.inertiaDeg (𝓞 F)).submatrix j j

def cusp (w : FinitePlace E) {r : ℕ+} (a : A.Class r) :=
  (lWeil (Φ.finite w r a).val frobenius).val

/-- In standard coordinates the corrected twist acts by inverse transpose,
allowing a permutation of the places above the base place. The GL formula
is only for individual unshifted cuspidal labels. -/
structure Chart (hv : v ∉ X.U.bad) where
  exchange : Equiv.Perm (FinitePlacesAbove E v)
  norm : ∀ w, Ideal.absNorm (exchange w).val.asIdeal = Ideal.absNorm w.val.asIdeal
  basis : ∀ w (z : (X.U.L v).dual), ∃ g : ComplexGL n,
    z.val.val * cols (Φ.std.index v hv w) = cols (Φ.std.index v hv w) * g.val
  action : ∀ x : FrobeniusLift (X.U.L v).toMatrixLGroup,
    ∃ y : FrobeniusLift (X.U.L v).toMatrixLGroup,
      (X.U.L v).twist * x.val * (X.U.L v).twist⁻¹ = (X.U.omega v).val * y.val ∧
      ∀ w, Opposite (standard Φ hv (exchange w) x) (standard Φ hv w y)
  labels : ∀ (w : FinitePlacesAbove E v) r (a : A.Class r),
    a ∈ Φ.unramified (exchange w).val r →
    A.dual r a ∈ Φ.unramified w.val r ∧
    Opposite (cusp Φ (exchange w).val a) (cusp Φ w.val (A.dual r a))

namespace Chart
variable {Φ} {hv : v ∉ X.U.bad} (C : Chart Φ hv)

include C in
theorem invariant (w : FinitePlacesAbove E v) (x y : FrobeniusLift (X.U.L v).toMatrixLGroup)
    (h : Quotient.mk (frobeniusConjugacy _) x = Quotient.mk _ y) :
    (standard Φ hv w y).charpoly = (standard Φ hv w x).charpoly := by
  obtain ⟨z, hz⟩ := Quotient.exact h
  obtain ⟨g, hg⟩ := C.basis w z
  let j := Φ.std.index v hv w
  let d := w.val.asIdeal.inertiaDeg (𝓞 F)
  have hp : z.val.val * x.val.val ^ d = y.val.val ^ d * z.val.val := by
    have h' : SemiconjBy z.val x.val y.val := hz
    simpa only [Units.val_mul, Units.val_pow_eq_pow_val] using
      congrArg Units.val (h'.pow_right d).eq
  have hc (a : FrobeniusLift (X.U.L v).toMatrixLGroup) :
      a.val.val ^ d * cols j = cols j * standard Φ hv w a :=
    columns j _ (Φ.std.stable v hv w a)
  have eq : g.val * standard Φ hv w x = standard Φ hv w y * g.val := by
    have he := congrArg (fun a => a * cols j) hp
    change z.val.val * x.val.val ^ d * cols j = y.val.val ^ d * z.val.val * cols j at he
    change z.val.val * cols j = cols j * g.val at hg
    rw [Matrix.mul_assoc, hc, ← Matrix.mul_assoc, hg, Matrix.mul_assoc, Matrix.mul_assoc (y.val.val ^ d), hg,
      ← Matrix.mul_assoc (y.val.val ^ d), hc, Matrix.mul_assoc] at he
    ext i k
    exact (left_cols j _ i k).symm.trans
      ((congrArg (fun B => B (j i) k) he).trans (left_cols j _ i k))
  have hh : g.val * standard Φ hv w x * g.val⁻¹ = standard Φ hv w y := by
    rw [eq, mul_assoc, Matrix.mul_nonsing_inv _ (Matrix.isUnits_det_units g), mul_one]
  rw [← hh, Matrix.charpoly_units_conj]

theorem one (w : FinitePlacesAbove E v) (b : Block A.Class)
    (h : b.label ∈ Φ.unramified (C.exchange w).val b.m) :
    Φ.blockPolynomial w.val (dualBlock A b) =
      reciprocal (Φ.blockPolynomial (C.exchange w).val b) := by
  have hq : 0 < Ideal.absNorm w.val.asIdeal :=
    Nat.pos_of_ne_zero ((Ideal.absNorm_ne_zero_iff _).mpr inferInstance)
  have hp := product (C.labels w b.m b.label h).2 hq b.n
  simp only [HeckeParameter.blockPolynomial, dualBlock, C.norm, bind_pure_comp,
    List.map_eq_map, List.map_map, Function.comp_def]
  exact hp

theorem sum (w : FinitePlacesAbove E v) (s : FormalSum A.Class)
    (h : ∀ b ∈ s, b.label ∈ Φ.unramified (C.exchange w).val b.m) :
    Φ.poly (dual A s) w.val = reciprocal (Φ.poly s (C.exchange w).val) := by
  change ((s.map (dualBlock A)).map (Φ.blockPolynomial w.val)).prod =
    reciprocal (s.map (Φ.blockPolynomial (C.exchange w).val)).prod
  rw [map_multiset_prod, Multiset.map_map, Multiset.map_map]
  exact congrArg Multiset.prod (Multiset.map_congr rfl fun b hb => C.one w b (h b hb))

end Chart

theorem formula (hc : ∀ᶠ v in cofinite, ∀ hv : v ∉ X.U.bad, Nonempty (Chart Φ hv)) :
    TwistFormula Φ := by
  intro V a s hs
  filter_upwards [hc, hs.2] with v hh hp hv x hx
  obtain ⟨C⟩ := hh (fun h => hv (a.val.good h))
  obtain ⟨y, hy, he⟩ := C.action x
  refine ⟨y, hy, fun w => ⟨?_, ?_⟩⟩
  · intro b hb
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.mp hb
    exact (C.labels w r.m r.label ((hp hv (C.exchange w)).1 r hr)).1
  · intro z hz
    change (standard Φ (fun h => hv (a.val.good h)) w z).charpoly = _
    rw [C.invariant w y z hz.symm, (he w).polynomial, C.sum w s (hp hv (C.exchange w)).1]
    exact congrArg reciprocal ((hp hv (C.exchange w)).2 x hx)

end HeckeDualBlocks

/-- The corrected twist formula on block sums from unshifted local data. -/
def HeckeDualBlocksStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] {A : CuspidalData.{u}} {X : HeckeStage F} {n : ℕ}
    (Φ : HeckeParameter X E A n),
    (∀ᶠ v in cofinite, ∀ hv : v ∉ X.U.bad, Nonempty (HeckeDualBlocks.Chart Φ hv)) →
    TwistFormula Φ ∧ Φ.Duality

end Langlands.Stabilization.Global
