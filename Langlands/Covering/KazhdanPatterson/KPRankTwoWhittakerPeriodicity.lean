import Langlands.Covering.GenuineCuspidalWhittaker.Vanishing
import Langlands.Covering.KazhdanPatterson.KPSemilocalWhittakerSpanning

/-! # Left transformation of the rank-two Whittaker coefficient -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory
open Langlands.Global Langlands.GeneralLinear
open Langlands.Covering.GenuineAutomorphic

universe u v

variable {K : Type u} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
  {E : Type v} [Group E] {p : E →* AdelicGL K r} {s : RationalGL K r →* E}

omit [CompactSpace (AdeleQuotient K)] in
/-- The quotient map of matrices over `𝔸_K` to matrices over `𝔸_K / K` is additive. -/
theorem matrixQuotientMap_add {a b : ℕ} (X Y : Matrix (Fin a) (Fin b) (Adeles K)) :
    matrixQuotientMap (X + Y) = matrixQuotientMap X + matrixQuotientMap Y := by
  ext i j
  exact map_add (adeleQuotientMap K) (X i j) (Y i j)

/-- **Left transformation of a block average.** Let `u` lift the radical of block shape
`(a, b)` compatibly with the lift `s` of the rational points, let `φ` be left invariant under
`s`, and let `ψ` be trivial on `K`. Translating the argument of the `ψ̄`-twisted block average
of `φ` on the left by `u(Y)` multiplies it by `ψ` of the simple root entry of `Y`. -/
theorem blockWhittakerAverage_lift_mul {a b : ℕ} {h : a + b = r}
    {u : AdelicBlockUnipotent K a b →* E}
    (hrat : ∀ C : Matrix (Fin a) (Fin b) K,
      u (Multiplicative.ofAdd (C.map (diagonal K))) = s (blockUnipotent h C))
    {φ : E → ℂ} (hφ : ∀ γ e, φ (s γ * e) = φ e)
    (ψ : AddChar (Adeles K) Circle) (hψK : ∀ c : K, ψ (diagonal K c) = 1)
    (Y : Matrix (Fin a) (Fin b) (Adeles K)) (e : E) :
    blockWhittakerAverage u ψ φ (u (Multiplicative.ofAdd Y) * e) =
      (ψ (blockSimpleRootEntry Y) : ℂ) * blockWhittakerAverage u ψ φ e := by
  let : MeasurableSpace (Matrix (Fin a) (Fin b) (AdeleQuotient K)) := borel _
  have : BorelSpace (Matrix (Fin a) (Fin b) (AdeleQuotient K)) := ⟨rfl⟩
  have := matrixQuotientHaar_isAddHaarMeasure K a b
  set g : Matrix (Fin a) (Fin b) (AdeleQuotient K) → ℂ := fun X =>
    ((ψ (-blockSimpleRootEntry (matrixLift X)) : Circle) : ℂ) * constantTermIntegrand u φ e X
    with hg
  have key : ∀ X : Matrix (Fin a) (Fin b) (AdeleQuotient K),
      ((ψ (-blockSimpleRootEntry (matrixLift X)) : Circle) : ℂ) *
          constantTermIntegrand u φ (u (Multiplicative.ofAdd Y) * e) X =
        (ψ (blockSimpleRootEntry Y) : ℂ) * g (X + matrixQuotientMap Y) := by
    intro X
    have hX : X + matrixQuotientMap Y = matrixQuotientMap (matrixLift X + Y) := by
      rw [matrixQuotientMap_add, matrixQuotientMap_matrixLift]
    obtain ⟨C, hC⟩ := exists_rational_of_matrixQuotientMap_eq
      ((matrixQuotientMap_matrixLift (X + matrixQuotientMap Y)).trans hX).symm
    have hint : constantTermIntegrand u φ (u (Multiplicative.ofAdd Y) * e) X =
        constantTermIntegrand u φ e (X + matrixQuotientMap Y) := by
      rw [hX, constantTermIntegrand_mk hrat hφ e]
      unfold constantTermIntegrand
      rw [← mul_assoc, ← map_mul, ← ofAdd_add]
    have hentry : -blockSimpleRootEntry (matrixLift X) =
        -blockSimpleRootEntry (matrixLift (X + matrixQuotientMap Y)) +
          blockSimpleRootEntry Y + blockSimpleRootEntry (C.map (diagonal K)) := by
      rw [hC, blockSimpleRootEntry_add, blockSimpleRootEntry_add]
      abel
    have hCψ : ψ (blockSimpleRootEntry (C.map (diagonal K))) = 1 := by
      unfold blockSimpleRootEntry
      split_ifs
      · exact hψK _
      · exact AddChar.map_zero_eq_one ψ
    rw [hint, hentry, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, hCψ, mul_one, hg]
    simp only [Circle.coe_mul]
    ring
  unfold blockWhittakerAverage
  simp_rw [key]
  rw [integral_const_mul]
  congr 1
  exact integral_add_right_eq_self g (matrixQuotientMap Y)

/-- **Left transformation of the rank-two Whittaker coefficient.** For a continuous function
`φ` on a group `E` lying over `GL₂(𝔸_K)` with a lift family `U`, left invariant under the lift
`s` of the rational points, and `ψ` trivial on `K`, translating the argument on the left by the
lift of the unipotent matrix with upper entry `y` multiplies the Whittaker coefficient by
`ψ(y)`. -/
theorem borelWhittakerCoefficient_rankTwo_lift_mul [TopologicalSpace E] [ContinuousMul E] {p : E →* AdelicGL K 2}
    {s : RationalGL K 2 →* E} (U : UnipotentLiftFamily p s)
    {φ : E → ℂ} (hφ : ∀ γ e, φ (s γ * e) = φ e)
    (ψ : AddChar (Adeles K) Circle) (hψK : ∀ c : K, ψ (diagonal K c) = 1)
    (Y : Matrix (Fin 1) (Fin 1) (Adeles K)) (e : E) :
    borelWhittakerCoefficient U ψ φ (U.lift (show 1 + 1 = 2 from rfl)
        (Multiplicative.ofAdd Y) * e) =
      (ψ (Y 0 0) : ℂ) * borelWhittakerCoefficient U ψ φ e := by
  have hfold : ∀ e', borelWhittakerCoefficient U ψ φ e' =
      blockWhittakerAverage (U.lift (show 1 + 1 = 2 from rfl)) ψ φ e' := by
    intro e'
    unfold borelWhittakerCoefficient
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil]
    have h0 : blockWhittakerAverage (U.lift (Nat.sub_add_cancel (Fin.isLt (0 : Fin 2)).le)) ψ φ =
        φ := funext fun x => CompatibleBorelLift.blockWhittakerAverage_zero _ ψ φ x
    exact congrArg (fun F => blockWhittakerAverage _ ψ F e') h0
  rw [hfold, hfold, blockWhittakerAverage_lift_mul (U.lift_rational _) hφ ψ hψK Y e]
  rfl

/-- If `h n h⁻¹` is the lift of a unipotent matrix whose upper entry `y` has `ψ(y) = 1`, then
the rank-two Whittaker coefficient takes the same value at `h n` and at `h`. -/
theorem borelWhittakerCoefficient_rankTwo_mul_eq_of_conj [TopologicalSpace E] [ContinuousMul E]
    {p : E →* AdelicGL K 2} {s : RationalGL K 2 →* E} (U : UnipotentLiftFamily p s)
    {φ : E → ℂ} (hφ : ∀ γ e, φ (s γ * e) = φ e)
    (ψ : AddChar (Adeles K) Circle) (hψK : ∀ c : K, ψ (diagonal K c) = 1)
    {h n : E} {Y : Matrix (Fin 1) (Fin 1) (Adeles K)}
    (hY : h * n * h⁻¹ = U.lift (show 1 + 1 = 2 from rfl) (Multiplicative.ofAdd Y))
    (hψY : ψ (Y 0 0) = 1) :
    borelWhittakerCoefficient U ψ φ (h * n) = borelWhittakerCoefficient U ψ φ h := by
  have hhn : h * n = U.lift (show 1 + 1 = 2 from rfl) (Multiplicative.ofAdd Y) * h := by
    rw [← hY, inv_mul_cancel_right]
  rw [hhn, borelWhittakerCoefficient_rankTwo_lift_mul U hφ ψ hψK Y h, hψY, Circle.coe_one, one_mul]

/-- The rank-two Whittaker coefficient of the right translate of `φ` by `n`, at `h`, equals that
of `φ` when `h n h⁻¹` is the lift of a unipotent matrix whose upper entry `y` has `ψ(y) = 1`. -/
theorem borelWhittakerCoefficient_rankTwo_rightTranslate_eq [TopologicalSpace E]
    [ContinuousMul E] {p : E →* AdelicGL K 2} {s : RationalGL K 2 →* E}
    (U : UnipotentLiftFamily p s) {φ : E → ℂ} (hφ : ∀ γ e, φ (s γ * e) = φ e)
    (ψ : AddChar (Adeles K) Circle) (hψK : ∀ c : K, ψ (diagonal K c) = 1)
    {h n : E} {Y : Matrix (Fin 1) (Fin 1) (Adeles K)}
    (hY : h * n * h⁻¹ = U.lift (show 1 + 1 = 2 from rfl) (Multiplicative.ofAdd Y))
    (hψY : ψ (Y 0 0) = 1) :
    borelWhittakerCoefficient U ψ (fun x => φ (x * n)) h = borelWhittakerCoefficient U ψ φ h := by
  rw [borelWhittakerCoefficient_mul_right U ψ φ n h]
  exact borelWhittakerCoefficient_rankTwo_mul_eq_of_conj U hφ ψ hψK hY hψY

omit [CompactSpace (AdeleQuotient K)] in
/-- The `(1, 1)` block unipotent matrix in `GL₂` is `[[1, z], [0, 1]]`. -/
theorem blockUnipotent_one_one_val {R : Type*} [CommRing R] (Z : Matrix (Fin 1) (Fin 1) R) :
    (blockUnipotent (show 1 + 1 = 2 from rfl) Z : Matrix (Fin 2) (Fin 2) R) =
      !![1, Z 0 0; 0, 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

omit [CompactSpace (AdeleQuotient K)] in
/-- Conjugating the `(1, 1)` block unipotent matrix by a diagonal element `P` of `GL₂` scales its
entry by `P₀₀ (P⁻¹)₁₁`. -/
theorem conj_blockUnipotent_one_one_of_diagonal {R : Type*} [CommRing R]
    (P : GeneralLinear 2 R) (h01 : (P : Matrix (Fin 2) (Fin 2) R) 0 1 = 0)
    (h10 : (P : Matrix (Fin 2) (Fin 2) R) 1 0 = 0) (Z : Matrix (Fin 1) (Fin 1) R) :
    P * blockUnipotent (show 1 + 1 = 2 from rfl) Z * P⁻¹ =
      blockUnipotent (show 1 + 1 = 2 from rfl)
        (Z.map fun y => (P : Matrix (Fin 2) (Fin 2) R) 0 0 * y *
          ((P⁻¹ : GeneralLinear 2 R) : Matrix (Fin 2) (Fin 2) R) 1 1) := by
  set A : Matrix (Fin 2) (Fin 2) R := (P : Matrix (Fin 2) (Fin 2) R) with hA
  set B : Matrix (Fin 2) (Fin 2) R := ((P⁻¹ : GeneralLinear 2 R) : Matrix (Fin 2) (Fin 2) R)
    with hB
  have hAB : A * B = 1 := by rw [hA, hB, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hBA : B * A = 1 := by rw [hA, hB, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  have e00 : A 0 0 * B 0 0 = 1 := by
    have := congrFun (congrFun hAB 0) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h01] using this
  have e11 : A 1 1 * B 1 1 = 1 := by
    have := congrFun (congrFun hAB 1) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, h10] using this
  have b01 : B 0 1 = 0 := by
    have h := congrFun (congrFun hAB 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h01, zero_mul, add_zero,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide)] at h
    have h' := congrFun (congrFun hBA 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h10, mul_zero, add_zero,
      Matrix.one_apply_eq] at h'
    calc B 0 1 = (B 0 0 * A 0 0) * B 0 1 := by rw [h', one_mul]
      _ = B 0 0 * (A 0 0 * B 0 1) := by ring
      _ = 0 := by rw [h, mul_zero]
  have b10 : B 1 0 = 0 := by
    have h := congrFun (congrFun hAB 1) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h10, zero_mul, zero_add,
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide)] at h
    have h' := congrFun (congrFun hBA 1) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h01, mul_zero, zero_add,
      Matrix.one_apply_eq] at h'
    calc B 1 0 = (B 1 1 * A 1 1) * B 1 0 := by rw [h', one_mul]
      _ = B 1 1 * (A 1 1 * B 1 0) := by ring
      _ = 0 := by rw [h, mul_zero]
  ext i j
  rw [Units.val_mul, Units.val_mul, blockUnipotent_one_one_val, blockUnipotent_one_one_val]
  change (A * !![1, Z 0 0; 0, 1] * B) i j = _
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, h01, h10, b01, b10, e00, e11]

omit [CompactSpace (AdeleQuotient K)] in
/-- For a diagonal element `P` of `GL₂`, the diagonal entries of `P⁻¹` are inverse to those of
`P`. -/
theorem diagonal_mul_inv_diagonal_entries {R : Type*} [CommRing R]
    (P : GeneralLinear 2 R) (h01 : (P : Matrix (Fin 2) (Fin 2) R) 0 1 = 0)
    (h10 : (P : Matrix (Fin 2) (Fin 2) R) 1 0 = 0) :
    (P : Matrix (Fin 2) (Fin 2) R) 0 0 *
        ((P⁻¹ : GeneralLinear 2 R) : Matrix (Fin 2) (Fin 2) R) 0 0 = 1 ∧
      (P : Matrix (Fin 2) (Fin 2) R) 1 1 *
        ((P⁻¹ : GeneralLinear 2 R) : Matrix (Fin 2) (Fin 2) R) 1 1 = 1 := by
  have hAB : (P : Matrix (Fin 2) (Fin 2) R) *
      ((P⁻¹ : GeneralLinear 2 R) : Matrix (Fin 2) (Fin 2) R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  constructor
  · simpa [Matrix.mul_apply, Fin.sum_univ_two, h01] using congrFun (congrFun hAB 0) 0
  · simpa [Matrix.mul_apply, Fin.sum_univ_two, h10] using congrFun (congrFun hAB 1) 1

omit [CompactSpace (AdeleQuotient K)] in
/-- **Conjugating the lifted unipotent radical by a diagonal element.** Let `p : E →* GL₂(𝔸_K)`
have central kernel killed by a positive integer, and let `U` be a lift family over `p`. For
`h ∈ E` with diagonal projection `P = p h`, conjugation by `h` carries the lift of the unipotent
matrix with upper entry `y` to the lift of the one with upper entry `P₀₀ y (P⁻¹)₁₁`. -/
theorem conj_unipotentLift_of_diagonal [TopologicalSpace E] {p : E →* AdelicGL K 2}
    {s : RationalGL K 2 →* E} (U : UnipotentLiftFamily p s)
    (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {n : ℕ} (hn : 0 < n)
    (hker : ∀ x, p x = 1 → x ^ n = 1) (h : E)
    (h01 : (p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 1 = 0)
    (h10 : (p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 0 = 0)
    (Y : Matrix (Fin 1) (Fin 1) (Adeles K)) :
    h * U.lift (show 1 + 1 = 2 from rfl) (Multiplicative.ofAdd Y) * h⁻¹ =
      U.lift (show 1 + 1 = 2 from rfl) (Multiplicative.ofAdd (Y.map fun y =>
        (p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 0 * y *
          (((p h)⁻¹ : AdelicGL K 2) : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 1)) := by
  set P := p h with hP
  set a := (P : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 0
  set d := (P : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 1
  set a' := ((P⁻¹ : AdelicGL K 2) : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 0
  set d' := ((P⁻¹ : AdelicGL K 2) : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 1
  obtain ⟨e00, e11⟩ := diagonal_mul_inv_diagonal_entries P h01 h10
  let sc : Matrix (Fin 1) (Fin 1) (Adeles K) →+ Matrix (Fin 1) (Fin 1) (Adeles K) :=
    ((AddMonoidHom.mulRight d).comp (AddMonoidHom.mulLeft a')).mapMatrix
  let u₁ : AdelicBlockUnipotent K 1 1 →* E :=
    (MulAut.conj h).toMonoidHom.comp
      ((U.lift (show 1 + 1 = 2 from rfl)).comp (AddMonoidHom.toMultiplicative sc))
  have hu₁ : IsUnipotentLift p (show 1 + 1 = 2 from rfl) u₁ := by
    intro X
    change p (h * U.lift _ (Multiplicative.ofAdd (sc X)) * h⁻¹) = _
    rw [map_mul, map_mul, map_inv, U.isUnipotentLift, ← hP,
      conj_blockUnipotent_one_one_of_diagonal P h01 h10]
    congr 1
    ext i j
    fin_cases i; fin_cases j
    change a * (a' * X 0 0 * d) * d' = X 0 0
    calc a * (a' * X 0 0 * d) * d' = (a * a') * X 0 0 * (d * d') := by ring
      _ = X 0 0 := by rw [e00, e11, one_mul, mul_one]
  have huniq := IsUnipotentLift.unique hcent hn hker hu₁ (U.isUnipotentLift _)
  have hY : sc (Y.map fun y => a * y * d') = Y := by
    ext i j
    fin_cases i; fin_cases j
    change a' * (a * Y 0 0 * d') * d = Y 0 0
    calc a' * (a * Y 0 0 * d') * d = (a * a') * Y 0 0 * (d * d') := by ring
      _ = Y 0 0 := by rw [e00, e11, one_mul, mul_one]
  have key := congrArg (fun f => f (Multiplicative.ofAdd (Y.map fun y => a * y * d'))) huniq
  rw [← key]
  change h * U.lift _ (Multiplicative.ofAdd Y) * h⁻¹ =
    h * U.lift _ (Multiplicative.ofAdd (sc (Y.map fun y => a * y * d'))) * h⁻¹
  rw [hY]


/-- **Right translation by a lifted unipotent element at a diagonal point.** In the setting of
`conj_unipotentLift_of_diagonal`, let `φ` be left invariant under `s` and let `ψ` be trivial on
`K`. If `ψ(P₀₀ y (P⁻¹)₁₁) = 1` for the upper entry `y` of `Y` and the projection `P` of `h`, then
right translation of `φ` by the lift of `Y` does not change the Whittaker coefficient at `h`. -/
theorem borelWhittakerCoefficient_rankTwo_rightTranslate_lift_eq [TopologicalSpace E]
    [ContinuousMul E] {p : E →* AdelicGL K 2} {s : RationalGL K 2 →* E}
    (U : UnipotentLiftFamily p s)
    (hcent : ∀ x, p x = 1 → ∀ y, x * y = y * x) {n : ℕ} (hn : 0 < n)
    (hker : ∀ x, p x = 1 → x ^ n = 1) {φ : E → ℂ} (hφ : ∀ γ e, φ (s γ * e) = φ e)
    (ψ : AddChar (Adeles K) Circle) (hψK : ∀ c : K, ψ (diagonal K c) = 1) (h : E)
    (h01 : (p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 1 = 0)
    (h10 : (p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 0 = 0)
    (Y : Matrix (Fin 1) (Fin 1) (Adeles K))
    (hψY : ψ ((p h : Matrix (Fin 2) (Fin 2) (Adeles K)) 0 0 * Y 0 0 *
      (((p h)⁻¹ : AdelicGL K 2) : Matrix (Fin 2) (Fin 2) (Adeles K)) 1 1) = 1) :
    borelWhittakerCoefficient U ψ
        (fun x => φ (x * U.lift (show 1 + 1 = 2 from rfl) (Multiplicative.ofAdd Y))) h =
      borelWhittakerCoefficient U ψ φ h :=
  borelWhittakerCoefficient_rankTwo_rightTranslate_eq U hφ ψ hψK
    (conj_unipotentLift_of_diagonal U hcent hn hker h h01 h10 Y) hψY

end Langlands.KazhdanPatterson
