import Langlands.BaseChange.WeylDiscriminantEigenvalues
import Langlands.BaseChange.OrdinaryWeylDifferential
import Langlands.BaseChange.AuxiliaryLocalRigidity

/-!
# Integrality of Weyl discriminants

The Weyl discriminant `D(γ)` of `γ ∈ GL_n(F)` is a coefficient of the characteristic
polynomial of an `n² × n²` matrix whose entries are polynomial in the entries of `γ` and
`γ⁻¹`. Hence it is defined over any commutative ring and commutes with ring homomorphisms.
For an integral matrix `X ∈ GL_n(O)` over a nonarchimedean local field, `D(X)` is integral
and reduces to the Weyl discriminant of the residue of `X`; if that residue is regular
semisimple, `D(X)` is a unit.
-/

noncomputable section

open Polynomial ValuativeRel

namespace Langlands.BaseChange.AuxiliaryTransfer

open Langlands.JacquetLanglands Langlands.BaseChange.ResidueRigidity

universe u

/-- The matrix of `Ad(X) - 1` in the basis of matrix units, over a commutative ring. -/
def adMat {R : Type*} [CommRing R] {n : ℕ} (X : Matrix.GeneralLinearGroup (Fin n) R) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) R :=
  Matrix.of fun p q => (X : Matrix (Fin n) (Fin n) R) p.1 q.1 *
    ((X⁻¹ : Matrix.GeneralLinearGroup (Fin n) R) : Matrix (Fin n) (Fin n) R) q.2 p.2 -
      if p = q then 1 else 0

/-- The Weyl discriminant over a commutative ring. -/
def weylDiscriminantRing {R : Type*} [CommRing R] {n : ℕ}
    (X : Matrix.GeneralLinearGroup (Fin n) R) : R :=
  (adMat X).charpoly.coeff n

theorem weylDiscriminant_eq_ring {F : Type*} [Field F] {n : ℕ} (γ : GeneralLinear n F) :
    weylDiscriminant γ = weylDiscriminantRing γ := by
  rw [weylDiscriminant, ← LinearMap.charpoly_toMatrix _ (Matrix.stdBasis F (Fin n) (Fin n)),
    weylDiscriminantRing]
  congr 3
  ext p q
  rw [toMatrix_linearAdjoint_sub_one_apply]
  rfl

theorem adMat_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (X : Matrix.GeneralLinearGroup (Fin n) R) :
    adMat (Matrix.GeneralLinearGroup.map φ X) = (adMat X).map φ := by
  ext p q
  simp only [adMat, Matrix.of_apply, Matrix.map_apply, map_sub, map_mul]
  rw [← map_inv]
  simp only [Matrix.GeneralLinearGroup.map_apply]
  split_ifs <;> simp

theorem map_weylDiscriminantRing {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {n : ℕ} (X : Matrix.GeneralLinearGroup (Fin n) R) :
    φ (weylDiscriminantRing X) = weylDiscriminantRing (Matrix.GeneralLinearGroup.map φ X) := by
  rw [weylDiscriminantRing, weylDiscriminantRing, adMat_map, Matrix.charpoly_map, coeff_map]

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] {n : ℕ}

omit [TopologicalSpace K] [IsNonarchimedeanLocalField K] in
theorem weylDiscriminant_integralMap (X : Matrix.GeneralLinearGroup (Fin n) 𝒪[K]) :
    weylDiscriminant (integralMap X) = ((weylDiscriminantRing X : 𝒪[K]) : K) := by
  rw [weylDiscriminant_eq_ring]
  exact (map_weylDiscriminantRing 𝒪[K].subtype X).symm

/-- **Integral Weyl discriminants.** If the residue of `X ∈ GL_n(O)` is regular semisimple,
the Weyl discriminant of `X` has valuation one. -/
theorem valuation_weylDiscriminant_eq_one (X : Matrix.GeneralLinearGroup (Fin n) 𝒪[K])
    (hX : IsRegularSemisimple (Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪[K]) X)) :
    valuation K (weylDiscriminant (integralMap X)) = 1 := by
  rw [weylDiscriminant_integralMap]
  have hu : IsUnit (weylDiscriminantRing X) := by
    obtain ⟨h1, h2⟩ := det_ordinaryWeylDifferential _ hX
    have hne : IsLocalRing.residue 𝒪[K] (weylDiscriminantRing X) ≠ 0 := by
      rw [map_weylDiscriminantRing, ← weylDiscriminant_eq_ring, ← h2]
      exact h1.ne_zero
    exact (residueData_of_irreducible (IsDiscreteValuationRing.exists_irreducible
      𝒪[K]).choose_spec).isUnit_of_map_ne_zero _ hne
  exact (Valuation.integer.integers (valuation K)).isUnit_iff_valuation_eq_one.1 hu

end Langlands.BaseChange.AuxiliaryTransfer
