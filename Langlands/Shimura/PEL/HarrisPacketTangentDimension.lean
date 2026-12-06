import Langlands.Shimura.PEL.HarrisKottwitzCohomologyDegree
import Langlands.Shimura.Unitary.SimilitudePairChart

/-! # Dimension of the Harris tangent quotient -/

noncomputable section

open Algebra NumberField
open scoped Classical

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

attribute [local instance 100] LieRing.ofAssociativeRing

local notation "φ" => D.complexLieChartEquiv C
local notation "d" => C.distinguished

private def lastIndex (hn : 1 < n) : Fin n := ⟨n - 1, by omega⟩

/-- The off-block column and row at the distinguished archimedean place. -/
def offBlockCoordinates :
    D.complexLieAlgebra →ₗ[ℂ] (Fin (n - 1) → ℂ × ℂ) where
  toFun X i :=
    let M := (φ X).matrices d
    let j := Fin.castLE (Nat.sub_le n 1) i
    let k := lastIndex C.rank_gt_one
    (M j k, M k j)
  map_add' X Y := by
    simp only [map_add]
    rfl
  map_smul' c X := by
    simp only [map_smul]
    rfl

private theorem offBlockCoordinates_eq_zero (X : D.complexLieAlgebra)
    (hX : X ∈ D.complexArchimedeanCentralizerLie C) : offBlockCoordinates D C X = 0 := by
  have hM : φ X ∈ harrisKAlgebra n (E →+* ℝ) d := by
    rw [← D.complexLieChartEquiv_map_centralizer C]
    exact ⟨X, hX, rfl⟩
  let M := (φ X).matrices d
  let J := signatureMatrix n (n - 1)
  change M * J = J * M at hM
  funext i
  let j := Fin.castLE (Nat.sub_le n 1) i
  let k := lastIndex C.rank_gt_one
  have hj : j.val < n - 1 := i.isLt
  have hk : ¬ k.val < n - 1 := Nat.lt_irrefl _
  change (M j k, M k j) = (0, 0)
  apply Prod.ext
  · have h := congrArg (fun N : Matrix (Fin n) (Fin n) ℂ => N j k) hM
    simp only [J, signatureMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul,
      ite_eq_right hk, ite_eq_left hj, mul_neg, mul_one, one_mul] at h
    change M j k = 0
    linear_combination -(1 / 2 : ℂ) * h
  · have h := congrArg (fun N : Matrix (Fin n) (Fin n) ℂ => N k j) hM
    simp only [J, signatureMatrix, Matrix.mul_diagonal, Matrix.diagonal_mul,
      ite_eq_right hk, ite_eq_left hj, neg_mul, mul_one, one_mul] at h
    change M k j = 0
    linear_combination (1 / 2 : ℂ) * h

private theorem offBlockCoordinates_surjective :
    Function.Surjective (offBlockCoordinates D C) := by
  intro v
  let k := lastIndex C.rank_gt_one
  let M : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun a b =>
    if h : a.val < n - 1 ∧ b = k then (v ⟨a.val, h.1⟩).1
    else if h : a = k ∧ b.val < n - 1 then (v ⟨b.val, h.2⟩).2
    else 0
  let Y := HarrisLieAlgebra.mk 0 (Pi.single d M)
  refine ⟨(φ).symm Y, ?_⟩
  funext i
  let j := Fin.castLE (Nat.sub_le n 1) i
  have hj : j.val < n - 1 := i.isLt
  have hk : ¬ k.val < n - 1 := Nat.lt_irrefl _
  change (((φ ((φ).symm Y)).matrices d) j k, ((φ ((φ).symm Y)).matrices d) k j) = v i
  rw [LieEquiv.apply_symm_apply]
  simp only [Y, HarrisLieAlgebra.matrices_mk, Pi.single_eq_same, M, Matrix.of_apply,
    hj, hk, and_self, false_and, dite_false, dite_true]
  exact Prod.eta _

/-- In the Harris matrix chart the tangent quotient has the two off-block coordinates
at the distinguished place, so its complex dimension is \(2(n-1)\). -/
theorem finrank_archimedeanTangent :
    Module.finrank ℂ (D.complexLieAlgebra ⧸ (D.complexArchimedeanCentralizerLie C).toSubmodule) =
      2 * (n - 1) := by
  let K := (D.complexArchimedeanCentralizerLie C).toSubmodule
  let f := K.liftQ (offBlockCoordinates D C) fun X hX =>
    LinearMap.mem_ker.mpr (offBlockCoordinates_eq_zero D C X hX)
  have hf : Function.Surjective f := by
    intro v
    obtain ⟨X, hX⟩ := offBlockCoordinates_surjective D C v
    exact ⟨K.mkQ X, hX⟩
  have hdim : Module.finrank ℂ (Fin (n - 1) → ℂ × ℂ) = 2 * (n - 1) := by
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_prod, Nat.mul_comm]
  apply le_antisymm (finrank_archimedeanTangent_le D C)
  rw [← hdim]
  have := D.finite_complexLieAlgebra
  exact LinearMap.finrank_le_finrank_of_surjective hf

end Langlands.Shimura.KottwitzReal
