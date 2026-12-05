import Mathlib.Algebra.Lie.LieTheorem
import Mathlib.Algebra.Lie.OfAssociative

/-!
# Common eigenvectors of commutative algebras

A commutative algebra over an algebraically closed field `Ω` of characteristic zero acting on
a nonzero finite-dimensional `Ω`-vector space has a common eigenvector (the algebra is only
asked to be a ring whose multiplication commutes), and its eigenvalues
form an `Ω`-algebra homomorphism to `Ω`. The proof applies Lie's theorem to the algebra with
the commutator bracket, which is abelian.
-/

namespace Langlands.LinearAlgebra

universe uΩ uA uV

/-- **Common eigenvectors of a commutative algebra.** Let `Ω` be an algebraically closed field
of characteristic zero, `A` an `Ω`-algebra whose multiplication is commutative
(`a * b = b * a` for all `a b : A`) and `V` a nonzero finite-dimensional `Ω`-vector space with
a compatible `A`-module structure. There are an `Ω`-algebra homomorphism `ω : A →ₐ[Ω] Ω` and a
nonzero `v ∈ V` with `a • v = ω a • v` for every `a ∈ A`. -/
theorem exists_algHom_eigenvector (Ω : Type uΩ) (A : Type uA) (V : Type uV) [Field Ω]
    [IsAlgClosed Ω] [CharZero Ω] [Ring A] [Algebra Ω A] [AddCommGroup V] [Module Ω V]
    [Module A V] [IsScalarTower Ω A V] [FiniteDimensional Ω V] [Nontrivial V]
    (hcomm : ∀ a b : A, a * b = b * a) :
    ∃ (ω : A →ₐ[Ω] Ω) (v : V), v ≠ 0 ∧ ∀ a : A, a • v = ω a • v := by
  let : LieRing A := LieRing.ofAssociativeRing
  let : LieAlgebra Ω A := LieAlgebra.ofAssociativeAlgebra
  let : LieRingModule A V := LieRingModule.ofAssociativeModule
  let : LieModule Ω A V := LieModule.ofAssociativeModule
  have : IsLieAbelian A := ⟨fun x y => by
    rw [LieRing.of_associative_ring_bracket, hcomm x y, sub_self]⟩
  obtain ⟨χ, hχ⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable Ω A V
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : LieModule.weightSpace V χ)
  have hv0' : v ≠ 0 := fun h => hv0 (Subtype.ext h)
  have hv' : ∀ a : A, a • v = χ a • v := fun a =>
    (LieModule.mem_weightSpace (χ : A → Ω) v).mp hv a
  have hinj : Function.Injective fun c : Ω => c • v := smul_left_injective Ω hv0'
  refine ⟨
    { toFun := χ
      map_one' := hinj (by
        change χ 1 • v = (1 : Ω) • v
        rw [← hv', one_smul, one_smul])
      map_mul' := fun a b => hinj (by
        change χ (a * b) • v = (χ a * χ b) • v
        rw [← hv', mul_smul, hv', smul_comm, hv', smul_smul, mul_comm])
      map_zero' := χ.map_zero
      map_add' := χ.map_add
      commutes' := fun r => hinj (by
        change χ (algebraMap Ω A r) • v = r • v
        rw [← hv', algebraMap_smul]) }, v, hv0', hv'⟩

end Langlands.LinearAlgebra
