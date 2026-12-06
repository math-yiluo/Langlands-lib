import Langlands.Representation.Archimedean.ExteriorPowerCircleWeights
import Langlands.Representation.Archimedean.RelativeCohomologyTangent
import Langlands.Shimura.Unitary.HarrisUnitaryPair

/-! # Diagonal circle weights of the Harris tangent representation -/

noncomputable section

open scoped BigOperators
open Langlands.Archimedean Module

set_option autoImplicit false

namespace Langlands.Shimura

universe v

variable {n : ℕ} {I : Type v} [DecidableEq I] (d : I)

local notation "Q" => harrisUnitaryStabilizerPair n I d
local notation "K" => LieSubalgebra.toSubmodule (HarishChandraPair.kAlgebra Q)
local notation "T" =>
  HarrisUnitaryLieAlgebra n I ⧸ K
local notation "B" => Fin (n - 1) ⊕ Fin (n - 1)

private def lastIndex (hn : 1 < n) : Fin n := ⟨n - 1, by omega⟩

private def offBlockIndices (hn : 1 < n) : B → Fin n × Fin n
  | .inl i => (Fin.castLE (Nat.sub_le n 1) i, lastIndex hn)
  | .inr i => (lastIndex hn, Fin.castLE (Nat.sub_le n 1) i)

private def offBlockCoordinates (hn : 1 < n) :
    HarrisUnitaryLieAlgebra n I →ₗ[ℂ] (B → ℂ) where
  toFun X i := X.matrices d (offBlockIndices hn i).1 (offBlockIndices hn i).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem ker_offBlockCoordinates (hn : 1 < n) :
    LinearMap.ker (offBlockCoordinates d hn) = K := by
  ext X
  rw [LinearMap.mem_ker]
  let M := X.matrices d
  let J := signatureMatrix n (n - 1)
  change offBlockCoordinates d hn X = 0 ↔ M * J = J * M
  constructor
  · intro h
    ext a b
    simp only [J, signatureMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul]
    by_cases ha : a.val < n - 1 <;> by_cases hb : b.val < n - 1
    · simp [ha, hb]
    · have hlast : b = lastIndex hn := Fin.ext (by
        change b.val = n - 1
        have := b.isLt
        omega)
      have hentry : M a b = 0 := by
        subst b
        exact congrFun h (Sum.inl ⟨a.val, ha⟩)
      simp [ha, hb, hentry]
    · have hlast : a = lastIndex hn := Fin.ext (by
        change a.val = n - 1
        have := a.isLt
        omega)
      have hentry : M a b = 0 := by
        subst a
        exact congrFun h (Sum.inr ⟨b.val, hb⟩)
      simp [ha, hb, hentry]
    · simp [ha, hb]
  · intro h
    funext i
    let k := lastIndex hn
    have hk : ¬ k.val < n - 1 := Nat.lt_irrefl _
    cases i with
    | inl i =>
      let j := Fin.castLE (Nat.sub_le n 1) i
      have hj : j.val < n - 1 := i.isLt
      have he := congrArg (fun N : Matrix (Fin n) (Fin n) ℂ => N j k) h
      simp only [J, signatureMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul,
        ite_eq_right hk, ite_eq_left hj, mul_neg, mul_one, one_mul] at he
      change M j k = 0
      linear_combination -(1 / 2 : ℂ) * he
    | inr i =>
      let j := Fin.castLE (Nat.sub_le n 1) i
      have hj : j.val < n - 1 := i.isLt
      have he := congrArg (fun N : Matrix (Fin n) (Fin n) ℂ => N k j) h
      simp only [J, signatureMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul,
        ite_eq_right hk, ite_eq_left hj, neg_mul, mul_one, one_mul] at he
      change M k j = 0
      linear_combination (1 / 2 : ℂ) * he

private theorem offBlockCoordinates_surjective (hn : 1 < n) :
    Function.Surjective (offBlockCoordinates d hn) := by
  intro f
  let k := lastIndex hn
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b =>
    if h : a.val < n - 1 ∧ b = k then f (Sum.inl ⟨a.val, h.1⟩)
    else if h : a = k ∧ b.val < n - 1 then f (Sum.inr ⟨b.val, h.2⟩)
    else 0
  let family : I → Matrix (Fin n) (Fin n) ℂ := Pi.single d M
  refine ⟨HarrisUnitaryLieAlgebra.mk family, ?_⟩
  funext i
  have hk : ¬ k.val < n - 1 := Nat.lt_irrefl _
  cases i with
  | inl i =>
    let j := Fin.castLE (Nat.sub_le n 1) i
    have hj : j.val < n - 1 := i.isLt
    change family d j k = f (Sum.inl i)
    simp only [family, Pi.single_eq_same, M, Matrix.of_apply, hj, and_self, dite_true]
    rfl
  | inr i =>
    let j := Fin.castLE (Nat.sub_le n 1) i
    have hj : j.val < n - 1 := i.isLt
    change family d k j = f (Sum.inr i)
    simp only [family, Pi.single_eq_same, M, Matrix.of_apply, hk, hj, false_and, and_self,
      dite_false, dite_true]
    rfl

/-- The unitary tangent quotient consists of the off-block column and row at the
distinguished place. -/
def harrisUnitaryTangentCoordinates (hn : 1 < n) : T ≃ₗ[ℂ] (B → ℂ) :=
  ((K).quotEquivOfEq _ (ker_offBlockCoordinates d hn).symm).trans
    ((offBlockCoordinates d hn).quotKerEquivOfSurjective (offBlockCoordinates_surjective d hn))

private theorem harrisUnitaryTangentCoordinates_mkQ (hn : 1 < n)
    (X : HarrisUnitaryLieAlgebra n I) :
    harrisUnitaryTangentCoordinates d hn ((K).mkQ X) =
      offBlockCoordinates d hn X :=
  rfl

private def diagonalCircleMatrices (c : Fin n → ℤ) :
    Circle →* (I → Matrix (Fin n) (Fin n) ℂ) where
  toFun z i := if i = d then Matrix.diagonal (fun j => ((z ^ c j : Circle) : ℂ)) else 1
  map_one' := by
    funext i
    by_cases hi : i = d <;> simp [hi, Matrix.diagonal_one]
  map_mul' z z' := by
    funext i
    by_cases hi : i = d <;>
      simp [hi, Pi.mul_apply, Matrix.diagonal_mul_diagonal, mul_zpow]

private theorem diagonalCircleMatrices_unitary (c : Fin n → ℤ) (z : Circle) :
    (diagonalCircleMatrices d c).toHomUnits z ∈ (harrisArchimedeanInvolution n I d).unitary := by
  rw [AlgebraInvolution.mem_unitary_iff]
  funext i
  change diagonalCircleMatrices d c z i *
    signatureAdjoint n (if i = d then n - 1 else n) (diagonalCircleMatrices d c z i) = 1
  by_cases hi : i = d
  · simp only [diagonalCircleMatrices, MonoidHom.coe_mk, OneHom.coe_mk, hi, ite_true]
    rw [signatureAdjoint_diagonal, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    apply congrArg Matrix.diagonal
    funext j
    change ((z ^ c j : Circle) : ℂ) * starRingEnd ℂ ((z ^ c j : Circle) : ℂ) = 1
    rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  · simp [diagonalCircleMatrices, hi, AlgebraInvolution.apply_one]

private def diagonalUnitaryCircle (c : Fin n → ℤ) : Circle →* HarrisUnitaryGroup n I d :=
  ((diagonalCircleMatrices d c).toHomUnits).codRestrict _
    (diagonalCircleMatrices_unitary d c)

private theorem diagonalUnitaryCircle_mem_compact (c : Fin n → ℤ) (z : Circle) :
    diagonalUnitaryCircle d c z ∈ harrisUnitaryCompact n I d := by
  change (harrisArchimedeanInvolution n I d).unitaryInclusion (diagonalUnitaryCircle d c z) ∈
    harrisKInfinity n I d
  rw [harrisKInfinity, ConjugationHom.stabilizer_eq_centralizer, Subgroup.mem_centralizer_iff]
  rintro _ ⟨w, rfl⟩
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    funext i
    let M := correctedComplexHom n (if i = d then n - 1 else n) (w : ℂ)
    change M * diagonalCircleMatrices d c z i = diagonalCircleMatrices d c z i * M
    by_cases hi : i = d
    · simp only [diagonalCircleMatrices, MonoidHom.coe_mk, OneHom.coe_mk, hi, ite_true,
        M, correctedComplexHom_apply, Matrix.diagonal_mul_diagonal, mul_comm]
    · simp [diagonalCircleMatrices, hi]
  · change _ * (1 : ℝˣ) = 1 * _
    simp

/-- A diagonal circle in the compact stabilizer, with exponents `c` at the
distinguished place and identity at the other places. -/
def harrisUnitaryCompactCircle (c : Fin n → ℤ) : Circle →* harrisUnitaryCompact n I d :=
  (diagonalUnitaryCircle d c).codRestrict _ (diagonalUnitaryCircle_mem_compact d c)

/-- The matrix of a compact circle element at an archimedean place. -/
theorem harrisUnitaryCompactCircle_apply_matrix (c : Fin n → ℤ) (z : Circle) (i : I) :
    ((harrisUnitaryCompactCircle d c z).val.val : I → Matrix (Fin n) (Fin n) ℂ) i =
      if i = d then Matrix.diagonal (fun j => ((z ^ c j : Circle) : ℂ)) else 1 :=
  rfl

/-- The entries in the off-block column and row have opposite weights. -/
def harrisUnitaryTangentWeight (hn : 1 < n) (c : Fin n → ℤ) (i : B) : ℤ :=
  c (offBlockIndices hn i).1 - c (offBlockIndices hn i).2

/-- The off-block basis of the unitary tangent quotient. -/
def harrisUnitaryTangentBasis (hn : 1 < n) : Basis B ℂ T :=
  (Pi.basisFun ℂ B).map (harrisUnitaryTangentCoordinates d hn).symm

private theorem tangentAction_coordinates (hn : 1 < n) (c : Fin n → ℤ) (z : Circle)
    (x : T) (i : B) :
    harrisUnitaryTangentCoordinates d hn ((Q).tangentAction (harrisUnitaryCompactCircle d c z) x) i =
      (z : ℂ) ^ harrisUnitaryTangentWeight hn c i * harrisUnitaryTangentCoordinates d hn x i := by
  obtain ⟨X, rfl⟩ := (K).mkQ_surjective x
  rw [HarishChandraPair.tangentAction_apply_mkQ,
    harrisUnitaryTangentCoordinates_mkQ, harrisUnitaryTangentCoordinates_mkQ]
  let a := (offBlockIndices hn i).1
  let b := (offBlockIndices hn i).2
  change (diagonalCircleMatrices d c z d * X.matrices d *
    diagonalCircleMatrices d c z⁻¹ d) a b =
      (z : ℂ) ^ (c a - c b) * X.matrices d a b
  simp only [diagonalCircleMatrices, MonoidHom.coe_mk, OneHom.coe_mk, ite_true,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Circle.coe_zpow, Circle.coe_inv,
    inv_zpow, zpow_sub₀ (Circle.coe_ne_zero z)]
  ring

/-- The two off-block coordinates in each pair have the two root weights of the circle. -/
theorem harrisUnitaryTangentBasis_mem_circleWeightSpace (hn : 1 < n)
    (c : Fin n → ℤ) (i : B) :
    harrisUnitaryTangentBasis d hn i ∈
      circleWeightSpace (fun z => (Q).tangentAction (harrisUnitaryCompactCircle d c z))
        (harrisUnitaryTangentWeight hn c i) := by
  rw [mem_circleWeightSpace]
  intro z
  apply (harrisUnitaryTangentCoordinates d hn).injective
  funext j
  rw [tangentAction_coordinates, map_smul]
  change _ = (z : ℂ) ^ harrisUnitaryTangentWeight hn c i *
    harrisUnitaryTangentCoordinates d hn (harrisUnitaryTangentBasis d hn i) j
  have he : harrisUnitaryTangentCoordinates d hn (harrisUnitaryTangentBasis d hn i) =
      Pi.single i 1 := by
    rw [harrisUnitaryTangentBasis, Basis.map_apply, LinearEquiv.apply_symm_apply, Pi.basisFun_apply]
  rw [he]
  by_cases hij : j = i
  · subst j
    rfl
  · rw [Pi.single_eq_of_ne hij, mul_zero, mul_zero]

private theorem tangentWeight_ne_zero (hn : 1 < n) {c : Fin n → ℤ}
    (hc : Function.Injective c) (i : B) : harrisUnitaryTangentWeight hn c i ≠ 0 := by
  intro hz
  have he := congrArg Fin.val (hc (sub_eq_zero.mp hz))
  cases i with
  | inl j =>
    change j.val = n - 1 at he
    exact (Nat.ne_of_lt j.isLt) he
  | inr j =>
    change n - 1 = j.val at he
    exact (Nat.ne_of_lt j.isLt) he.symm

private theorem tangentWeight_inr (hn : 1 < n) (c : Fin n → ℤ) (i : Fin (n - 1)) :
    harrisUnitaryTangentWeight hn c (Sum.inr i) =
      -harrisUnitaryTangentWeight hn c (Sum.inl i) := by
  change c (lastIndex hn) - c (Fin.castLE (Nat.sub_le n 1) i) =
    -(c (Fin.castLE (Nat.sub_le n 1) i) - c (lastIndex hn))
  ring

private theorem card_positive_tangentWeights (hn : 1 < n) {c : Fin n → ℤ}
    (hc : Function.Injective c) :
    (positiveWeightIndices (harrisUnitaryTangentWeight hn c)).card = n - 1 := by
  let w := harrisUnitaryTangentWeight hn c
  have hopposite (i : Fin (n - 1)) : w (Sum.inr i) = -w (Sum.inl i) :=
    tangentWeight_inr hn c i
  have hcard : (positiveWeightIndices w).card = (Finset.univ : Finset (Fin (n - 1))).card := by
    refine Finset.card_bij (fun i _ => Sum.elim id id i) (fun _ _ => Finset.mem_univ _)
      ?_ ?_
    · intro i hi j hj hij
      simp only [positiveWeightIndices, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      cases i with
      | inl a =>
        cases j with
        | inl b => exact congrArg Sum.inl hij
        | inr b =>
          change a = b at hij
          subst b
          rw [hopposite] at hj
          omega
      | inr a =>
        cases j with
        | inl b =>
          change a = b at hij
          subst b
          rw [hopposite] at hi
          omega
        | inr b => exact congrArg Sum.inr hij
    · intro i _
      by_cases hi : 0 < w (Sum.inl i)
      · exact ⟨Sum.inl i, by simp [positiveWeightIndices, hi], rfl⟩
      · have hz := tangentWeight_ne_zero hn hc (Sum.inl i)
        refine ⟨Sum.inr i, ?_, rfl⟩
        simp only [positiveWeightIndices, Finset.mem_filter, Finset.mem_univ, true_and]
        have hz' : w (Sum.inl i) ≠ 0 := hz
        rw [hopposite]
        omega
  simpa using hcard

/-- The largest weight across the exterior degrees is the sum of the positive
off-block weights. -/
def harrisUnitaryTangentTopWeight (hn : 1 < n) (c : Fin n → ℤ) : ℤ :=
  ∑ i ∈ positiveWeightIndices (harrisUnitaryTangentWeight hn c), harrisUnitaryTangentWeight hn c i

/-- For a regular diagonal circle, this largest weight occurs on a single line in
degree `n - 1` and occurs in no other degree. -/
theorem finrank_harrisUnitaryTangentExterior_topWeight (hn : 1 < n) {c : Fin n → ℤ}
    (hc : Function.Injective c) (q : ℕ) :
    Module.finrank ℂ
        (circleWeightSpace (fun z => (Q).tangentExteriorAction q (harrisUnitaryCompactCircle d c z))
          (harrisUnitaryTangentTopWeight hn c)) =
      if q = n - 1 then 1 else 0 := by
  let e := Fintype.equivFin B
  let _ : LinearOrder B := LinearOrder.lift' e e.injective
  have h := finrank_exteriorPower_circleWeightSpace_positiveSum
    (w := harrisUnitaryTangentWeight hn c) (b := harrisUnitaryTangentBasis d hn)
    (hb := harrisUnitaryTangentBasis_mem_circleWeightSpace d hn c) (tangentWeight_ne_zero hn hc) q
  rw [card_positive_tangentWeights hn hc] at h
  exact h

/-- No exterior degree contains a weight above the sum of the positive tangent weights. -/
theorem harrisUnitaryTangentExterior_weightSpace_eq_bot (hn : 1 < n) {c : Fin n → ℤ}
    (q : ℕ) {m : ℤ} (hm : harrisUnitaryTangentTopWeight hn c < m) :
    circleWeightSpace (fun z => (Q).tangentExteriorAction q (harrisUnitaryCompactCircle d c z)) m =
      ⊥ := by
  let e := Fintype.equivFin B
  let _ : LinearOrder B := LinearOrder.lift' e e.injective
  exact exteriorPower_circleWeightSpace_eq_bot_of_lt (q := q)
    (w := harrisUnitaryTangentWeight hn c) (b := harrisUnitaryTangentBasis d hn)
    (hb := harrisUnitaryTangentBasis_mem_circleWeightSpace d hn c) hm

end Langlands.Shimura
