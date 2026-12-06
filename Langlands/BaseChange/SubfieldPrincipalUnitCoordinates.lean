import Langlands.BushnellKutzko.CuspidalMatrixIntertwining
import Langlands.BushnellKutzko.SubfieldIntegerArithmetic
import Langlands.Group.LieKolchin.Triangularization
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Langlands.Representation.Archimedean.Kostant.NilpotentConjugacy

/-! # Integral coordinates for a subfield principal unit -/

noncomputable section

namespace Langlands.BaseChange

open BushnellKutzko IsDiscreteValuationRing IsLocalRing ValuativeRel
open Matrix

universe u v

section Subfield

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (K : Type v) [Field K] [Algebra F K]
  [FiniteDimensional F K]

local notation "O" => 𝒪[F]
local notation "R" => subfieldIntegers F K

/-- The reduction of the multiplication matrix of a principal unit minus the
identity is nilpotent in every integral basis. -/
theorem isNilpotent_residue_leftMul_sub_one {n : ℕ}
    (b : Module.Basis (Fin n) O R) (y : R)
    (hy : y - 1 ∈ subfieldMaximalIdeal F K) :
    IsNilpotent ((residue O).mapMatrix (Algebra.leftMulMatrix b (y - 1))) := by
  let := subfieldIntegers_isDiscreteValuationRing F K
  obtain ⟨π, hπ⟩ := exists_irreducible O
  let e := subfieldRamificationIndex F K
  have hpow := Ideal.pow_mem_pow hy e
  rw [← map_baseMaximalIdeal F K, hπ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton,
    Ideal.mem_span_singleton] at hpow
  obtain ⟨z, hz⟩ := hpow
  have hπbar : residue O π = 0 := by
    rw [residue_eq_zero_iff, hπ.maximalIdeal_eq]
    exact Ideal.subset_span (Set.mem_singleton π)
  have hred : (residue O).mapMatrix (algebraMap O (Matrix (Fin n) (Fin n) O) π) = 0 := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.algebraMap_matrix_apply, hij, hπbar]
  refine ⟨e, ?_⟩
  rw [← map_pow, ← map_pow, hz, map_mul, AlgHom.commutes, map_mul, hred, zero_mul]

end Subfield

/-- Multiplication by a principal unit becomes upper unitriangular modulo the
lower maximal ideal after an integral change of basis. -/
def SubfieldPrincipalUnitCoordinatesStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (K : Type v) [Field K] [Algebra F K]
    [FiniteDimensional F K] (n : ℕ) (b : Module.Basis (Fin n) 𝒪[F] (subfieldIntegers F K))
    (y : subfieldIntegers F K), y - 1 ∈ subfieldMaximalIdeal F K →
    ∃ P : GL (Fin n) 𝒪[F],
      ∀ i j : Fin n, j ≤ i →
        (residue 𝒪[F]).mapMatrix
          ((P⁻¹).val * Algebra.leftMulMatrix b (y - 1) * P.val) i j = 0

/-- Proof of `SubfieldPrincipalUnitCoordinatesStatement`. -/
theorem subfieldPrincipalUnitCoordinates : SubfieldPrincipalUnitCoordinatesStatement.{u, v} := by
  intro F _ _ _ _ K _ _ _ n b y hy
  let A := Algebra.leftMulMatrix b (y - 1)
  let ρ := residue 𝒪[F]
  obtain ⟨u, htri⟩ := Langlands.Archimedean.Kostant.exists_conj_strictUpper_field
    (ρ.mapMatrix A) (isNilpotent_residue_leftMul_sub_one K b y hy)
  let g : GL (Fin n) (ResidueField 𝒪[F]) := u⁻¹
  obtain ⟨h, hh⟩ := IntegralMatrices.map_residue_surjective (n := n) (O := 𝒪[F]) g
  have hhP : ρ.mapMatrix h.val = (u⁻¹).val := congrArg Units.val hh
  have hhQ : ρ.mapMatrix (h⁻¹).val = u.val := calc
    ρ.mapMatrix (h⁻¹).val = (Matrix.GeneralLinearGroup.map ρ (h⁻¹)).val := rfl
    _ = ((Matrix.GeneralLinearGroup.map ρ h)⁻¹).val := by rw [map_inv]
    _ = (g⁻¹).val := congrArg (fun x => (x⁻¹).val) hh
    _ = u.val := by simp only [g, inv_inv]
  refine ⟨h, fun i j hij => ?_⟩
  change ρ.mapMatrix ((h⁻¹).val * A * h.val) i j = 0
  rw [map_mul, map_mul, hhP, hhQ]
  exact htri i j hij

end Langlands.BaseChange
