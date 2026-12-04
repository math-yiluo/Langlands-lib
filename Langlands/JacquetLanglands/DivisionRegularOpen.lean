import Langlands.JacquetLanglands.RegularElliptic
import Langlands.JacquetLanglands.DivisionUnits
import Mathlib.RingTheory.PowerBasis
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # The regular set of the unit group of a central division algebra is open

For a field `F` and a central division algebra `D` over `F` of reduced degree `d`, an element
`a` of `D` whose powers `1, a, …, a^(d-1)` are linearly independent over `F` has minimal
polynomial equal to its reduced characteristic polynomial
(`reducedCharpoly_eq_minpoly_of_linearIndependent`). In characteristic `0` a unit is therefore
regular (separable reduced characteristic polynomial) exactly when its first `d` powers are
linearly independent (`isRegular_iff_linearIndependent_pow`).

A finite family in a vector space is linearly independent exactly when some linear map to
`ι → F` sends it to a matrix with nonzero determinant
(`linearIndependent_iff_exists_det_ne_zero`). Over a nonarchimedean local field, with `D`
carrying its module topology, this makes linear independence of the first `d` powers an open
condition, and so the regular set of `Dˣ` is open (`isOpen_setOf_isRegular`).
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.JacquetLanglands

open _root_.Polynomial
open Langlands.CentralSimple

universe u uι uV

section LinearAlgebra

variable (F : Type u) [Field F]

/-- A finite family `v` in an `F`-vector space is linearly independent if and only if some
linear map `φ : V → (ι → F)` makes the square matrix `(φ (v i) j)` invertible. -/
theorem linearIndependent_iff_exists_det_ne_zero {ι : Type uι} {V : Type uV} [Fintype ι]
    [DecidableEq ι] [AddCommGroup V] [Module F V] (v : ι → V) :
    LinearIndependent F v ↔
      ∃ φ : V →ₗ[F] (ι → F), (Matrix.of fun i j => φ (v i) j).det ≠ 0 := by
  constructor
  · intro h
    have hker : LinearMap.ker (Fintype.linearCombination F v) = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro c hc
      funext i
      exact Fintype.linearIndependent_iff.1 h c (by
        rw [Fintype.linearCombination_apply] at hc
        exact hc) i
    obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective _ hker
    refine ⟨φ, ?_⟩
    have hone : (Matrix.of fun i j => φ (v i) j) = 1 := by
      ext i j
      have h1 := LinearMap.congr_fun hφ (Pi.single i 1)
      rw [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul,
        LinearMap.id_apply] at h1
      rw [Matrix.of_apply, h1, Matrix.one_apply, Pi.single_apply]
      exact if_congr eq_comm rfl rfl
    rw [hone, Matrix.det_one]
    exact one_ne_zero
  · rintro ⟨φ, hφ⟩
    exact LinearIndependent.of_comp φ (Matrix.linearIndependent_rows_of_det_ne_zero hφ)

end LinearAlgebra

section Algebra

variable (F : Type u) [Field F] (D : Type u) [DivisionRing D] [Algebra F D]
  [FiniteDimensional F D] [Algebra.IsCentral F D]

/-- If the powers `a ^ i`, `i < d`, are linearly independent over `F`, `d` the reduced degree
of `D`, then the reduced characteristic polynomial of `a` is its minimal polynomial. -/
theorem reducedCharpoly_eq_minpoly_of_linearIndependent (a : D)
    (h : LinearIndependent F fun i : Fin (reducedDegree F D) => a ^ (i : ℕ)) :
    reducedCharpoly F D a = minpoly F a := by
  have hint : IsIntegral F a := Algebra.IsIntegral.isIntegral a
  have hqp : minpoly F a ∣ reducedCharpoly F D a :=
    minpoly.dvd F a (CentralDivision.aeval_reducedCharpoly F D a)
  refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
    (reducedCharpoly_monic F D a) hqp ?_
  rw [reducedCharpoly_natDegree]
  by_contra hle
  have hlt := not_le.mp hle
  have hsum := aeval_eq_sum_range' (R := F) hlt a
  rw [minpoly.aeval] at hsum
  have hzero := Fintype.linearIndependent_iff.1 h (fun i => (minpoly F a).coeff i) (by
    rw [Fin.sum_univ_eq_sum_range (fun i => (minpoly F a).coeff i • a ^ i)]
    exact hsum.symm) ⟨(minpoly F a).natDegree, hlt⟩
  rw [(minpoly.monic hint).coeff_natDegree] at hzero
  exact one_ne_zero hzero

/-- In characteristic `0`, a unit `g'` of `D` is regular if and only if its powers
`g' ^ i`, `i < d`, are linearly independent over `F`, `d` the reduced degree of `D`. -/
theorem isRegular_iff_linearIndependent_pow [CharZero F] (g' : Dˣ) :
    IsRegular F D g' ↔
      LinearIndependent F fun i : Fin (reducedDegree F D) => (g' : D) ^ (i : ℕ) := by
  constructor
  · intro h
    have hpq := reducedCharpoly_eq_minpoly_of_separable F D (g' : D) h
    have hd : (minpoly F (g' : D)).natDegree = reducedDegree F D := by
      rw [← hpq, reducedCharpoly_natDegree]
    have hli := linearIndependent_pow (K := F) (g' : D)
    rw [hd] at hli
    exact hli
  · intro h
    unfold IsRegular
    rw [reducedCharpoly_eq_minpoly_of_linearIndependent F D _ h]
    exact (minpoly.irreducible (Algebra.IsIntegral.isIntegral _)).separable

end Algebra

section Topology

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (D : Type u) [DivisionRing D] [Algebra F D] [FiniteDimensional F D]
  [TopologicalSpace D] [IsModuleTopology F D]

/-- For the module topology on `D` over a nonarchimedean local field `F`, linear independence of
the first `d` powers is an open condition on `D`. -/
theorem isOpen_setOf_linearIndependent_pow (d : ℕ) :
    IsOpen {a : D | LinearIndependent F fun i : Fin d => a ^ (i : ℕ)} := by
  have := isTopologicalRing F D
  have := Langlands.BruhatTits.localField_t2Space F
  have := IsModuleTopology.toContinuousAdd F D
  have hset : {a : D | LinearIndependent F fun i : Fin d => a ^ (i : ℕ)} =
      ⋃ φ : D →ₗ[F] (Fin d → F),
        {a : D | (Matrix.of fun (i : Fin d) (j : Fin d) => φ (a ^ (i : ℕ)) j).det ≠ 0} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    exact linearIndependent_iff_exists_det_ne_zero F _
  rw [hset]
  refine isOpen_iUnion fun φ => ?_
  have hφ : Continuous φ := IsModuleTopology.continuous_of_linearMap φ
  have hc : Continuous fun a : D =>
      (Matrix.of fun (i : Fin d) (j : Fin d) => φ (a ^ (i : ℕ)) j).det := by
    refine Continuous.matrix_det ?_
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact (continuous_apply j).comp (hφ.comp (continuous_pow _))
  exact isOpen_ne_fun hc continuous_const

variable [Algebra.IsCentral F D]

/-- Over a nonarchimedean local field of characteristic `0`, the regular units of a central
division algebra form an open subset of `Dˣ`. -/
theorem isOpen_setOf_isRegular [CharZero F] : IsOpen {g' : Dˣ | IsRegular F D g'} := by
  have hset : {g' : Dˣ | IsRegular F D g'} = (Units.val : Dˣ → D) ⁻¹'
      {a : D | LinearIndependent F fun i : Fin (reducedDegree F D) => a ^ (i : ℕ)} := by
    ext g'
    exact isRegular_iff_linearIndependent_pow F D g'
  rw [hset]
  exact (isOpen_setOf_linearIndependent_pow F D _).preimage Units.continuous_val

end Topology

end Langlands.JacquetLanglands
