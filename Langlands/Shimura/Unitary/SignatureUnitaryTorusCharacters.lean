import Langlands.Shimura.Unitary.SignatureTorusWeyl
import Langlands.Shimura.Unitary.SignatureUnitaryCentralCover
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Integral characters on the diagonal torus of a signature unitary group -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open GeneralLinear.BlockShape
open scoped BigOperators ComplexConjugate Matrix

variable {n : ℕ} (r : ℕ)

local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "D" => blockScalar (singletons n) ℂ

private theorem blockScalar_matrix (a : Fin n → ℂˣ) :
    (D a : M) = Matrix.diagonal (fun j => (a j : ℂ)) := by
  ext i j
  simpa only [Matrix.diagonal_apply] using singletons_blockScalar_apply ℂ a i j

/-- Diagonal matrices with unit circle entries preserve every diagonal signature form. -/
def signatureCircleDiagonal : (Fin n → Circle) →* signatureUnitary n r where
  toFun z := ⟨D (fun j => Circle.toUnits (z j)), by
    rw [signatureUnitary, AlgebraInvolution.mem_unitary_iff, blockScalar_matrix,
      signatureAdjoint_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext j
    change (z j : ℂ) * conj (z j : ℂ) = 1
    rw [Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]⟩
  map_one' := by
    apply Subtype.ext
    change D (fun _ => Circle.toUnits 1) = 1
    calc
      D (fun _ => Circle.toUnits 1) = D 1 :=
        congrArg D (funext fun _ => map_one Circle.toUnits)
      _ = 1 := map_one D
  map_mul' z w := by
    apply Subtype.ext
    change D (fun j => Circle.toUnits (z j * w j)) =
      D (fun j => Circle.toUnits (z j)) * D (fun j => Circle.toUnits (w j))
    rw [← map_mul]
    exact congrArg D (funext fun j => map_mul Circle.toUnits (z j) (w j))

@[simp] theorem signatureCircleDiagonal_matrix (z : Fin n → Circle) :
    (signatureCircleDiagonal r z).val.val = Matrix.diagonal (fun j => (z j : ℂ)) :=
  blockScalar_matrix _

@[simp] theorem signatureCircleDiagonal_const (z : Circle) :
    signatureCircleDiagonal (n := n) r (fun _ => z) = signatureCircleScalar n r z := by
  apply Subtype.ext
  apply Units.ext
  exact signatureCircleDiagonal_matrix r _

/-- The determinant in circle coordinates is the product of the entries. -/
@[simp] theorem signatureDeterminant_circleDiagonal (z : Fin n → Circle) :
    signatureDeterminant n r (signatureCircleDiagonal r z) = ∏ j, z j := by
  apply Circle.ext
  change (signatureCircleDiagonal r z).val.val.det = Circle.coeHom (∏ j, z j)
  rw [signatureCircleDiagonal_matrix, Matrix.det_diagonal, map_prod]
  rfl

theorem signatureCircleDiagonal_injective :
    Function.Injective (signatureCircleDiagonal (n := n) r) := by
  intro z w h
  funext j
  apply Circle.ext
  have hEntry := congrArg (fun g : signatureUnitary n r => g.val.val j j) h
  simpa only [signatureCircleDiagonal_matrix, Matrix.diagonal_apply_eq] using hEntry

theorem signatureCircleDiagonal_range :
    (signatureCircleDiagonal (n := n) r).range = signatureDiagonalTorus n r := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    exact ⟨fun j => Circle.toUnits (z j), rfl⟩
  · intro g hg
    change ∃ a : Fin n → ℂˣ, D a = g.val at hg
    obtain ⟨a, ha⟩ := hg
    have hgMatrix : g.val.val = Matrix.diagonal (fun j => (a j : ℂ)) :=
      (congrArg Units.val ha).symm.trans (blockScalar_matrix a)
    have hunit := ((signatureAdjoint n r).mem_unitary_iff g.val).mp g.property
    rw [hgMatrix, signatureAdjoint_diagonal, Matrix.diagonal_mul_diagonal] at hunit
    have hnorm (j : Fin n) : ‖(a j : ℂ)‖ = 1 := by
      have h := congrArg (fun X : M => X j j) hunit
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at h
      change (a j : ℂ) * conj (a j : ℂ) = 1 at h
      rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_one,
        Complex.ofReal_inj] at h
      nlinarith [norm_nonneg (a j : ℂ)]
    let z (j : Fin n) : Circle := ⟨a j, mem_sphere_zero_iff_norm.mpr (hnorm j)⟩
    refine ⟨z, ?_⟩
    apply Subtype.ext
    apply Units.ext
    rw [signatureCircleDiagonal_matrix, hgMatrix]

/-- The product map giving the determinant of the diagonal torus. -/
def circleCoordinateProduct (n : ℕ) : (Fin n → Circle) →* Circle where
  toFun z := ∏ j, z j
  map_one' := by simp
  map_mul' z w := by simp [Finset.prod_mul_distrib]

/-- The diagonal subgroup of the determinant-one signature unitary group. -/
def signatureDetOneTorus (n r : ℕ) : Subgroup (signatureDetOne n r) :=
  (signatureDiagonalTorus n r).comap (signatureDetOne n r).subtype

/-- Circle coordinates identify the determinant-one torus with the kernel of the product. -/
def signatureDetOneTorusEquiv : (circleCoordinateProduct n).ker ≃* signatureDetOneTorus n r := by
  let d : (circleCoordinateProduct n).ker →* signatureDetOneTorus n r :=
    { toFun := fun z => ⟨⟨signatureCircleDiagonal r z.val, by
          rw [MonoidHom.mem_ker, signatureDeterminant_circleDiagonal]
          exact (show (∏ j, z.val j) = 1 from z.property)⟩, by
        change signatureCircleDiagonal r z.val ∈ signatureDiagonalTorus n r
        rw [← signatureCircleDiagonal_range r]
        exact ⟨z.val, rfl⟩⟩
      map_one' := Subtype.ext (Subtype.ext (map_one (signatureCircleDiagonal r)))
      map_mul' := fun z w => Subtype.ext (Subtype.ext
        (map_mul (signatureCircleDiagonal r) z.val w.val)) }
  refine MulEquiv.ofBijective d ⟨?_, ?_⟩
  · intro z w h
    exact Subtype.ext (signatureCircleDiagonal_injective r
      (congrArg (fun t : signatureDetOneTorus n r => t.val.val) h))
  · intro t
    have ht : t.val.val ∈ (signatureCircleDiagonal (n := n) r).range := by
      rw [signatureCircleDiagonal_range]
      exact t.property
    obtain ⟨z, hz⟩ := ht
    have hzDet : z ∈ (circleCoordinateProduct n).ker := by
      change (∏ j, z j) = 1
      rw [← signatureDeterminant_circleDiagonal r, hz]
      exact t.val.property
    exact ⟨⟨z, hzDet⟩, Subtype.ext (Subtype.ext hz)⟩

/-- An integral exponent tuple defines a circle character on the determinant-one torus. -/
def signatureDetOneTorusCharacter (m : Fin n → ℤ) :
    signatureDetOneTorus n r →* Circle where
  toFun t := ∏ j, ((signatureDetOneTorusEquiv r).symm t).val j ^ m j
  map_one' := by simp
  map_mul' z w := by simp [mul_zpow, Finset.prod_mul_distrib]

/-- Scalar roots of unity belong to the determinant-one diagonal torus. -/
def signatureDetOneTorusScalar (z : Circle) (hz : z ^ n = 1) : signatureDetOneTorus n r :=
  ⟨signatureDetOneScalar n r z hz, by
    change signatureCircleScalar n r z ∈ signatureDiagonalTorus n r
    rw [← signatureCircleDiagonal_range, ← signatureCircleDiagonal_const r z]
    exact ⟨fun _ => z, rfl⟩⟩

private theorem prod_circle_zpow (z : Circle) (m : Fin n → ℤ) (s : Finset (Fin n)) :
    (∏ j ∈ s, z ^ m j) = z ^ (∑ j ∈ s, m j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, zpow_add]

/-- A diagonal character evaluates at a scalar root of unity by the sum of its exponents. -/
theorem signatureDetOneTorusCharacter_scalar (m : Fin n → ℤ) (z : Circle) (hz : z ^ n = 1) :
    signatureDetOneTorusCharacter r m (signatureDetOneTorusScalar r z hz) =
      z ^ (∑ j, m j) := by
  let t : (circleCoordinateProduct n).ker := ⟨fun _ => z, by
    change (∏ _ : Fin n, z) = 1
    simpa using hz⟩
  have ht : signatureDetOneTorusEquiv r t = signatureDetOneTorusScalar r z hz :=
    Subtype.ext (Subtype.ext (signatureCircleDiagonal_const r z))
  rw [← ht]
  change (∏ j, ((signatureDetOneTorusEquiv r).symm
    (signatureDetOneTorusEquiv r t)).val j ^ m j) = _
  rw [MulEquiv.symm_apply_apply]
  exact prod_circle_zpow z m Finset.univ

/-- A common translation of all exponents has trivial restriction to determinant one. -/
theorem signatureDetOneTorusCharacter_translate (m : Fin n → ℤ) (c : ℤ) :
    signatureDetOneTorusCharacter r (fun j => m j + c) = signatureDetOneTorusCharacter r m := by
  apply MonoidHom.ext
  intro t
  let z := (signatureDetOneTorusEquiv r).symm t
  change (∏ j, z.val j ^ (m j + c)) = ∏ j, z.val j ^ m j
  simp_rw [zpow_add, Finset.prod_mul_distrib, Finset.prod_zpow]
  have hz : (∏ j, z.val j) = 1 := z.property
  rw [hz, one_zpow, mul_one]

private theorem prod_circle_exp (x : Fin n → ℝ) :
    (∏ j, Circle.exp (x j)) = Circle.exp (∑ j, x j) := by
  have h (s : Finset (Fin n)) :
      (∏ j ∈ s, Circle.exp (x j)) = Circle.exp (∑ j ∈ s, x j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, ih, Circle.exp_add]
  exact h Finset.univ

/-- Exponentiating a real diagonal tuple of trace zero gives a point of the
determinant-one torus. -/
def signatureDetOneTorusExp (x : Fin n → ℝ) (hx : ∑ j, x j = 0) : signatureDetOneTorus n r :=
  signatureDetOneTorusEquiv r ⟨fun j => Circle.exp (x j), by
    change (∏ j, Circle.exp (x j)) = 1
    rw [prod_circle_exp, hx, Circle.exp_zero]⟩

/-- On the exponential of a trace-zero diagonal, an integral character
is the exponential of the corresponding linear functional. -/
theorem signatureDetOneTorusCharacter_exp (m : Fin n → ℤ) (x : Fin n → ℝ)
    (hx : ∑ j, x j = 0) :
    signatureDetOneTorusCharacter r m (signatureDetOneTorusExp r x hx) =
      Circle.exp (∑ j, (m j : ℝ) * x j) := by
  unfold signatureDetOneTorusCharacter signatureDetOneTorusExp
  simp only [MonoidHom.coe_mk, OneHom.coe_mk, MulEquiv.symm_apply_apply,
    ← Circle.exp_intCast_mul, prod_circle_exp]

/-- A permuted Harish-Chandra weight restricts to the integral character with
the same coordinates after removing the common half-sum translation. -/
theorem signatureDetOneTorusCharacter_shifted_exp (m : Fin n → ℤ)
    (w : Equiv.Perm (Fin n)) (x : Fin n → ℝ) (hx : ∑ j, x j = 0) :
    signatureDetOneTorusCharacter r (fun j => m (w j) - ((w j).val : ℤ))
      (signatureDetOneTorusExp r x hx) =
      Circle.exp (∑ j, ((m (w j) : ℝ) + ((n : ℝ) - 1) / 2 - ((w j).val : ℝ)) * x j) := by
  rw [signatureDetOneTorusCharacter_exp]
  have hEntry (j : Fin n) :
      ((m (w j) : ℝ) + ((n : ℝ) - 1) / 2 - ((w j).val : ℝ)) * x j =
        ((m (w j) : ℝ) - ((w j).val : ℝ)) * x j + (((n : ℝ) - 1) / 2) * x j := by
    ring
  simp_rw [hEntry, Finset.sum_add_distrib, ← Finset.mul_sum, hx, mul_zero, add_zero,
    Int.cast_sub, Int.cast_natCast]

/-- Equal characters on the determinant-one torus have exponent tuples differing
by a common translation. -/
theorem signatureDetOneTorusCharacter_eq_iff (m k : Fin n → ℤ) :
    signatureDetOneTorusCharacter r m = signatureDetOneTorusCharacter r k ↔
      ∃ c : ℤ, ∀ j, m j = k j + c := by
  refine ⟨fun h => ?_, ?_⟩
  · have hDiff (i j : Fin n) : m i - m j = k i - k j := by
      have hEval (t : ℝ) : Circle.exp (((m i : ℝ) - (m j : ℝ)) * t) =
          Circle.exp (((k i : ℝ) - (k j : ℝ)) * t) := by
        let x : Fin n → ℝ := Pi.single i t - Pi.single j t
        have hx : ∑ l, x l = 0 := by
          simp [x, Finset.sum_sub_distrib, Pi.single_apply, Finset.sum_ite_eq']
        have hSum (a : Fin n → ℤ) :
            (∑ l, (a l : ℝ) * x l) = ((a i : ℝ) - (a j : ℝ)) * t := by
          simp [x, mul_sub, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, mul_ite,
            Finset.sum_ite_eq']
        have hAt := DFunLike.congr_fun h (signatureDetOneTorusExp r x hx)
        simpa only [signatureDetOneTorusCharacter_exp, hSum] using hAt
      let a : ℝ := (m i : ℝ) - (m j : ℝ)
      let b : ℝ := (k i : ℝ) - (k j : ℝ)
      have hab : a = b := by
        by_contra hne
        let t := Real.pi / (a - b)
        have hπ : (a - b) * t = Real.pi := by
          dsimp [t]
          rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hne)]
        apply Circle.exp_pi_ne_one
        rw [← hπ, sub_mul, Circle.exp_sub, hEval t, div_self']
      change (m i : ℝ) - (m j : ℝ) = (k i : ℝ) - (k j : ℝ) at hab
      exact_mod_cast hab
    by_cases hn : Nonempty (Fin n)
    · obtain ⟨i⟩ := hn
      exact ⟨m i - k i, fun j => by linarith [hDiff j i]⟩
    · exact ⟨0, fun j => (hn ⟨j⟩).elim⟩
  · rintro ⟨c, hc⟩
    rw [show m = fun j => k j + c from funext hc, signatureDetOneTorusCharacter_translate]

/-- A regular integral dominant weight has distinct shifted Weyl translates
even after restriction to the determinant-one torus. -/
theorem signatureDetOneTorusCharacter_shifted_injective (hn : 0 < n) {m : Fin n → ℤ}
    (hm : Antitone m) :
    Function.Injective (fun w : Equiv.Perm (Fin n) =>
      signatureDetOneTorusCharacter r (fun j => m (w j) - ((w j).val : ℤ))) := by
  intro v w h
  let a (j : Fin n) : ℤ := m j - (j.val : ℤ)
  obtain ⟨c, hc⟩ := (signatureDetOneTorusCharacter_eq_iff r _ _).mp h
  change ∀ j, a (v j) = a (w j) + c at hc
  have hsum : (∑ j, a (v j)) = ∑ j, (a (w j) + c) := Finset.sum_congr rfl fun j _ => hc j
  rw [Finset.sum_add_distrib, Equiv.sum_comp v a, Equiv.sum_comp w a, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hprod : (n : ℤ) * c = 0 := by linarith
  have hc0 : c = 0 := (mul_eq_zero.mp hprod).resolve_left (by exact_mod_cast hn.ne')
  have ha : StrictAnti a := by
    intro i j hij
    have hij' : i.val < j.val := hij
    have hle := hm hij.le
    dsimp [a]
    omega
  apply Equiv.ext
  intro j
  apply ha.injective
  simpa only [hc0, add_zero] using hc j

/-- Subtracting the half-sum of roots after permuting the shifted weight
gives the same exponent sum as the original weight. -/
theorem signatureDetOneTorusCharacter_shifted_scalar (m : Fin n → ℤ)
    (w : Equiv.Perm (Fin n)) (z : Circle) (hz : z ^ n = 1) :
    signatureDetOneTorusCharacter r (fun j => m (w j) - ((w j).val : ℤ) + (j.val : ℤ))
      (signatureDetOneTorusScalar r z hz) = z ^ (∑ j, m j) := by
  rw [signatureDetOneTorusCharacter_scalar, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Equiv.sum_comp w m, Equiv.sum_comp w (fun j : Fin n => (j.val : ℤ)), sub_add_cancel]

end Langlands.Shimura
