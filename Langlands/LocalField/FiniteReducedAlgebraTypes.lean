import Langlands.LocalField.FiniteSubextensionsBoundedDegreeProof
import Mathlib.Algebra.Algebra.Pi
import Mathlib.RingTheory.Artinian.Module

/-! # Finitely many finite reduced algebra types of bounded dimension -/

noncomputable section

namespace Langlands.LocalField

open Module

universe u v

/-- Finite-dimensional commutative reduced algebras of bounded dimension over a
characteristic-zero local field have a finite family of algebra models. -/
def FiniteReducedAlgebraTypesStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (d : ℕ),
    ∃ (I : Type u) (_ : Finite I) (C : I → Type u) (_ : ∀ i, CommRing (C i))
      (_ : ∀ i, Algebra F (C i)), (∀ i, FiniteDimensional F (C i) ∧ IsReduced (C i)) ∧
      ∀ (A : Type v) [CommRing A] [Algebra F A] [FiniteDimensional F A] [IsReduced A],
        finrank F A ≤ d → ∃ i : I, Nonempty (A ≃ₐ[F] C i)

theorem finiteReducedAlgebraTypes : FiniteReducedAlgebraTypesStatement.{u, v} := by
  classical
  intro F _ _ _ _ _ d
  let E := {K : IntermediateField F (AlgebraicClosure F) |
    FiniteDimensional F K ∧ finrank F K ≤ d}
  have : Finite E := (finiteSubextensionsBoundedDegree F d).to_subtype
  let I := Σ k : Fin (d + 1), Fin k.val → E
  let C (i : I) := ∀ j : Fin i.1.val, (i.2 j).val
  have (i : I) (j : Fin i.1.val) : FiniteDimensional F (i.2 j).val := (i.2 j).property.1
  refine ⟨I, inferInstance, C, inferInstance, inferInstance, fun i => ⟨?_, ?_⟩, ?_⟩
  · change FiniteDimensional F (∀ j : Fin i.1.val, (i.2 j).val)
    infer_instance
  · change IsReduced (∀ j : Fin i.1.val, (i.2 j).val)
    infer_instance
  intro A _ _ _ _ hA
  have : IsArtinianRing A := IsArtinianRing.of_finite F A
  let J := MaximalSpectrum A
  let : Fintype J := Fintype.ofFinite J
  let K (j : J) := A ⧸ j.asIdeal
  let (j : J) : Field (K j) := Ideal.Quotient.field j.asIdeal
  let f (j : J) : A →ₐ[F] K j := IsScalarTower.toAlgHom F A (K j)
  have hf (j : J) : Function.Surjective (f j) := Ideal.Quotient.mk_surjective
  have (j : J) : FiniteDimensional F (K j) := Module.Finite.of_surjective (f j).toLinearMap (hf j)
  let e : A ≃ₐ[F] (∀ j : J, K j) := (IsArtinianRing.equivPi A).restrictScalars F
  have hDim : Fintype.card J ≤ finrank F A := by
    rw [e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
    have h := Finset.sum_le_sum (fun (j : J) (_ : j ∈ Finset.univ) =>
      show 1 ≤ finrank F (K j) from Module.finrank_pos)
    simpa using h
  let g (j : J) : K j →ₐ[F] AlgebraicClosure F := IsAlgClosed.lift
  let L (j : J) := (g j).fieldRange
  let a (j : J) : K j ≃ₐ[F] L j := AlgEquiv.ofInjectiveField (g j)
  have hL (j : J) : FiniteDimensional F (L j) ∧ finrank F (L j) ≤ d :=
    ⟨Module.Finite.equiv (a j).toLinearEquiv, by
      rw [← (a j).toLinearEquiv.finrank_eq]
      exact ((f j).toLinearMap.finrank_le_finrank_of_surjective (hf j)).trans hA⟩
  let k : Fin (d + 1) := ⟨Fintype.card J, Nat.lt_succ_of_le (hDim.trans hA)⟩
  let j₀ : Fin k.val ≃ J := (Fintype.equivFin J).symm
  let i : I := ⟨k, fun t => ⟨L (j₀ t), hL (j₀ t)⟩⟩
  let b : (∀ j : J, L j) ≃ₐ[F] C i := (AlgEquiv.piCongrLeft F (fun j : J => ↥(L j)) j₀).symm
  exact ⟨i, ⟨(e.trans (AlgEquiv.piCongrRight a)).trans b⟩⟩

end Langlands.LocalField
