import Langlands.Endoscopy.Classical.SplitBC
import Langlands.Endoscopy.Parameter.ConjugateDuality
import Langlands.GroupScheme.OrthogonalMatrix.Basic
import Langlands.Shimura.Unitary.KottwitzDualGroup
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Matrix splitting and parameter comparisons for split B and C

Coordinate targets derived from AGIKMS §§1.2, 1.5 and A.3.
-/

noncomputable section
namespace Langlands.Endoscopy.SplitBC

open scoped _root_.Matrix
open Parameter
universe u

/-- Isotropic flag, upper triangular stabilizer and its torus decomposition. -/
def FlagStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (b : Family) (n : ℕ),
    IsUnit (gram b n F) ∧
    (∀ k ≤ n, Module.finrank F (flag b n F k) = k ∧
      ∀ v ∈ flag b n F k, ∀ w ∈ flag b n F k, v ⬝ᵥ (gram b n F *ᵥ w) = 0) ∧
    (∀ g : points b n F, g ∈ borel b n F ↔
      ∀ k ≤ n, (flag b n F k).map g.val.val.toLin' = flag b n F k) ∧
    (∀ g : points b n F, g ∈ borel b n F ↔
      ∃ t : torus b n F, ∃ a : unipotent b n F, g = t.val * a.val)

/-- The parameterization gives exactly the diagonal subgroup. -/
def TorusStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (b : Family) (n : ℕ),
    Function.Injective (diagonal (n := n) (F := F) b) ∧
    (∀ t : Fin n → Fˣ, diagonal b t ∈ points b n F) ∧
    (∀ g : points b n F, g ∈ torus b n F ↔ ∀ i j, i ≠ j → g.val i j = 0)

/-- Matrix membership and additive parametrization of each pinned subgroup. -/
def RootStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (b : Family) (n : ℕ) (i : Fin n),
    RootLaws b F i ∧ Function.Injective (rootMatrix (F := F) b i) ∧
    ∀ x : F,
      let A := rootMatrix b i x
      Aᵀ * gram b n F * A = gram b n F ∧ A.det = 1

/-- The action of the actual diagonal matrices on root parameters. -/
def ConjugationStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (b : Family) (n : ℕ) (i : Fin n)
    (t : Fin n → Fˣ) (x : F),
    (diagonal b t).val * rootMatrix b i x * ((diagonal b t)⁻¹).val =
      rootMatrix b i ((simpleRoot b i t).val * x)

/-- Adjacent entries on U and the coefficients of the pinned root polynomials. -/
def CoordinateStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (b : Family) (n : ℕ) (i : Fin n),
    (∀ a : unipotent b n F, (coordinate b i a).toAdd = a.val.val (row b i) (nextCol b i)) ∧
    (∀ a c : unipotent b n F, (coordinate b i (a * c)).toAdd =
      (coordinate b i a).toAdd + (coordinate b i c).toAdd) ∧
    (∀ (j : Fin n) (x : F), rootMatrix b j x (row b i) (nextCol b i) =
      if i = j then x else 0)

/-- Restriction to each simple root is ψ itself and is nontrivial there. -/
def WhittakerStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (b : Family) (n : ℕ) (ψ : AddChar F ℂ), ψ ≠ 1 →
    (∀ a : unipotent b n F, (whittaker b n ψ a).val =
      ψ (∑ i : Fin n, a.val.val (row b i) (nextCol b i))) ∧
    ∀ (i : Fin n) (h : RootLaws b F i),
      (whittaker b n ψ).comp (rootHom b i h) = ψ.toMonoidHom.toHomUnits ∧
      (whittaker b n ψ).comp (rootHom b i h) ≠ 1

/-- The last roots in isolation, including the reflected and quadratic entries. -/
def RankOneStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (t : Fˣ) (x : F),
    gram .sp 1 F = !![0, 1; -1, 0] ∧
    gram .oddSO 1 F = !![0, 0, 1; 0, 1, 0; 1, 0, 0] ∧
    simpleRoot .sp (0 : Fin 1) (fun _ => t) = t ^ 2 ∧
    simpleRoot .oddSO (0 : Fin 1) (fun _ => t) = t ∧
    rootMatrix .sp (0 : Fin 1) x = !![1, x; 0, 1] ∧
    rootMatrix .oddSO (0 : Fin 1) x = !![1, x, -(x ^ 2 / 2); 0, 1, -x; 0, 0, 1]

/-- Place hyperbolic pairs in block order, skipping the middle in odd dimension. -/
def blockIndex (b : Family) (n : ℕ) : Fin n ⊕ Fin n → Index b n
  | .inl i => row b i
  | .inr i => (row b i).rev

/-- The symplectic point model and the even polar part of the odd form. -/
def BlockFormStatement : Prop :=
  ∀ (F : Type u) [Field F] [CharZero F] (n : ℕ),
    let s := blockIndex .sp n
    let o := blockIndex .oddSO n
    Function.Bijective s ∧ Function.Injective o ∧
    (gram .sp n F).submatrix s s = -Matrix.J (Fin n) F ∧
    (gram .oddSO n F).submatrix o o = GroupScheme.OrthogonalMatrix.polarMatrix (Fin n) F ∧
    ∀ g : GeneralLinear (2 * n) F, g ∈ points .sp n F ↔
      g.val.submatrix s s ∈ Matrix.symplecticGroup (Fin n) F

/-- Change from the signed antidiagonal basis to the A.3 basis over ℂ. -/
def signedChange (b : Family) (n : ℕ) : Mat b n ℂ :=
  Matrix.diagonal fun i => if i.val < n then 1 else
    if i.rev.val < n then (-1 : ℂ) ^ i.rev.val else Complex.I ^ n

/-- The alternating signs in the GL twist and the A.3 forms. -/
def SignedFormStatement : Prop :=
  ∀ (b : Family) (n : ℕ),
    let C := signedChange b n
    IsUnit C ∧ Cᵀ * gram b n ℂ * C = Shimura.KottwitzDual.signedAntidiagonal (size b n) ℂ

/-- The two standard representations and the change of basis for a general parameter. -/
def DualStatement : Prop :=
  ∀ n : ℕ,
    ForOddSO n (standard .oddSO n) ∧ ForSp n (standard .sp n) ∧
    ∀ (Γ : Type u) [Group Γ],
      (∀ ρ : Γ →* GeneralLinear (2 * n) ℂ, ForOddSO n ρ ↔
        ∃ C : GeneralLinear (2 * n) ℂ, ∀ γ, C * ρ γ * C⁻¹ ∈ dual .oddSO n) ∧
      (∀ ρ : Γ →* GeneralLinear (2 * n + 1) ℂ, ForSp n ρ ↔
        ∃ C : GeneralLinear (2 * n + 1) ℂ, ∀ γ, C * ρ γ * C⁻¹ ∈ dual .sp n)

/-- The matrix and parameter targets together. -/
def SplittingStatement : Prop :=
  FlagStatement.{u} ∧ TorusStatement.{u} ∧ RootStatement.{u} ∧ ConjugationStatement.{u} ∧
  CoordinateStatement.{u} ∧ WhittakerStatement.{u} ∧ RankOneStatement.{u} ∧
  BlockFormStatement.{u} ∧ SignedFormStatement ∧ DualStatement.{u}

section Specializations
variable {F : Type u} [Field F]

example (t : Fˣ) : simpleRoot .sp (0 : Fin 1) (fun _ => t) = t ^ 2 := rfl
example (t : Fˣ) : simpleRoot .oddSO (0 : Fin 1) (fun _ => t) = t := rfl

example : rootMatrix .sp (0 : Fin 1) (3 : ℚ) = !![1, 3; 0, 1] := by
  ext i j
  simp [rootMatrix, rootVector, Matrix.sub_apply, Matrix.add_apply, Matrix.single_apply,
    Matrix.one_apply, Matrix.zero_apply, smul_eq_mul, Fin.ext_iff, row, nextCol]
  change Fin 2 at i j
  fin_cases i <;> fin_cases j <;>
    norm_num [size]

example : rootMatrix .oddSO (0 : Fin 1) (3 : ℚ) = !![1, 3, -9 / 2; 0, 1, -3; 0, 0, 1] := by
  ext i j
  simp [rootMatrix, rootVector, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.single_apply, Matrix.one_apply, smul_eq_mul, Fin.ext_iff, row, nextCol]
  change Fin 3 at i j
  fin_cases i <;> fin_cases j <;>
    norm_num [size]

example (h : RootLaws .sp F (0 : Fin 1)) (ψ : AddChar F ℂ) : Multiplicative F →* ℂˣ :=
  (whittaker .sp 1 ψ).comp (rootHom .sp 0 h)
example (h : RootLaws .oddSO F (0 : Fin 1)) (ψ : AddChar F ℂ) : Multiplicative F →* ℂˣ :=
  (whittaker .oddSO 1 ψ).comp (rootHom .oddSO 0 h)

example : Prop := ForOddSO 1 (standard .oddSO 1)
example : Prop := ForSp 1 (standard .sp 1)
end Specializations

end Langlands.Endoscopy.SplitBC
