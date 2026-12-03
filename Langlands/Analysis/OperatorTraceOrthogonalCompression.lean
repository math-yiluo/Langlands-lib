import Langlands.Analysis.OperatorTraceProof
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Orthogonal compression of integrated trace-class actions -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.Analysis.OperatorIdeals

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The diagonal block of a bounded operator on a closed Hilbert subspace. -/
def orthogonalCompression (S : Submodule ℂ H) [S.HasOrthogonalProjection]
    (A : H →L[ℂ] H) : S →L[ℂ] S :=
  (S.orthogonalProjectionOnto.comp A).comp S.subtypeL

/-- A trace-class operator has trace equal to the sum of the traces of its
trace-class diagonal blocks along a closed subspace and its orthogonal complement. -/
theorem operatorTrace_orthogonalCompression_add (S : Submodule ℂ H) [CompleteSpace S]
    (A : H →L[ℂ] H) (hA : IsTraceClass A) :
    IsTraceClass (orthogonalCompression S A) ∧
      IsTraceClass (orthogonalCompression Sᗮ A) ∧
      operatorTrace A = operatorTrace (orthogonalCompression S A) +
        operatorTrace (orthogonalCompression Sᗮ A) := by
  have hS := operatorTraceCyclicity H S A S.orthogonalProjectionOnto S.subtypeL hA
  have hSc := operatorTraceCyclicity H Sᗮ A Sᗮ.orthogonalProjectionOnto Sᗮ.subtypeL hA
  refine ⟨hS.1, hSc.1, ?_⟩
  have he : A = A.comp (S.subtypeL.comp S.orthogonalProjectionOnto) +
      A.comp (Sᗮ.subtypeL.comp Sᗮ.orthogonalProjectionOnto) := by
    ext x
    change A x = A (S.starProjection x) + A (Sᗮ.starProjection x)
    rw [← map_add, S.starProjection_add_starProjection_orthogonal]
  calc
    operatorTrace A = operatorTrace (A.comp (S.subtypeL.comp S.orthogonalProjectionOnto) +
        A.comp (Sᗮ.subtypeL.comp Sᗮ.orthogonalProjectionOnto)) := congrArg operatorTrace he
    _ = _ := (operatorTrace_add _ _ hS.2.1 hSc.2.1).trans (congrArg₂ (· + ·) hS.2.2.symm hSc.2.2.symm)

/-- Vectorwise integration commutes with compression onto a closed Hilbert
subspace. This applies to compactly supported test actions defined by Bochner integration. -/
theorem orthogonalCompression_apply_integral (S : Submodule ℂ H) [CompleteSpace S]
    {X : Type*} [MeasurableSpace X] {μ : Measure X} (A : H →L[ℂ] H)
    (action : X → H →L[ℂ] H) (f : X → ℂ)
    (hA : ∀ x : H, Integrable (fun g => f g • action g x) μ ∧
      A x = ∫ g, f g • action g x ∂μ) (x : S) :
    Integrable (fun g => f g • orthogonalCompression S (action g) x) μ ∧
      orthogonalCompression S A x = ∫ g, f g • orthogonalCompression S (action g) x ∂μ := by
  have he (g : X) : f g • orthogonalCompression S (action g) x =
      S.orthogonalProjectionOnto (f g • action g x.val) :=
    (map_smul S.orthogonalProjectionOnto _ _).symm
  simp_rw [he]
  refine ⟨S.orthogonalProjectionOnto.integrable_comp (hA x.val).1, ?_⟩
  rw [S.orthogonalProjectionOnto.integral_comp_comm (hA x.val).1, ← (hA x.val).2]
  rfl

/-- On an invariant subspace, a compressed action agrees with the restricted action. -/
theorem subtype_orthogonalCompression_apply (S : Submodule ℂ H) [CompleteSpace S]
    (A : H →L[ℂ] H) (hA : ∀ x : S, A x.val ∈ S) (x : S) :
    (orthogonalCompression S A x : H) = A x.val := by
  exact S.starProjection_eq_self_iff.mpr (hA x)

/-- On the orthogonal complement of an invariant subspace, compression
agrees with the quotient action in the orthogonal realization. -/
theorem orthogonalProjectionOnto_comp_eq_compression (S : Submodule ℂ H) [CompleteSpace S]
    (A : H →L[ℂ] H) (hA : ∀ x : S, A x.val ∈ S) (x : H) :
    Sᗮ.orthogonalProjectionOnto (A x) =
      orthogonalCompression Sᗮ A (Sᗮ.orthogonalProjectionOnto x) := by
  have hzero : Sᗮ.orthogonalProjectionOnto (A (S.starProjection x)) = 0 := by
    have hmem : A (S.starProjection x) ∈ S := hA (S.orthogonalProjectionOnto x)
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal]
    exact hmem
  have h := congrArg (fun y : H => Sᗮ.orthogonalProjectionOnto (A y))
    (S.starProjection_add_starProjection_orthogonal x)
  simp only [map_add, hzero, zero_add] at h
  exact h.symm

end Langlands.Analysis.OperatorIdeals
