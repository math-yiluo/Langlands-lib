import Langlands.Representation.RealReductive.TwistedTraceAdditivityStatement

/-! # Proof of additivity of integrated twisted traces -/

open Langlands.Analysis.OperatorIdeals MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

private theorem compression_comp_of_invariant_right
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (S : Submodule ℂ V) [CompleteSpace S] (A B : V →L[ℂ] V)
    (hB : ∀ x : S, B (x : V) ∈ S) :
    orthogonalCompression S (A ∘L B) =
      orthogonalCompression S A ∘L orthogonalCompression S B := by
  apply ContinuousLinearMap.ext
  intro x
  change S.orthogonalProjectionOnto (A (B (x : V))) =
    S.orthogonalProjectionOnto (A (orthogonalCompression S B x : V))
  rw [subtype_orthogonalCompression_apply S B hB]

private theorem orthogonal_compression_comp_of_invariant_left
    {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (S : Submodule ℂ V) [CompleteSpace S] (A B : V →L[ℂ] V)
    (hA : ∀ x : S, A (x : V) ∈ S) :
    orthogonalCompression Sᗮ (A ∘L B) =
      orthogonalCompression Sᗮ A ∘L orthogonalCompression Sᗮ B := by
  apply ContinuousLinearMap.ext
  intro x
  exact orthogonalProjectionOnto_comp_eq_compression S A hA (B (x : V))

/-- Additivity for restriction and quotient of a twisted integrated trace. -/
theorem twistedTraceAdditivity : TwistedTraceAdditivityStatement.{u, v} := by
  intro G V _ _ _ _ _ H _ _ μ f π B S _ hπ hB πS πQ hπS hπQ c
  rintro ⟨T, hT, rfl, hTx⟩
  obtain ⟨hTS, hTQ, htrace⟩ := operatorTrace_orthogonalCompression_add S T hT
  refine ⟨_, _, ⟨orthogonalCompression S T, hTS, rfl, ?_⟩,
    ⟨orthogonalCompression Sᗮ T, hTQ, rfl, ?_⟩, htrace⟩
  · intro x
    have h := orthogonalCompression_apply_integral S T
      (fun g : H => π (g : G) ∘L B) (fun g => f (g : G)) hTx x
    simpa only [compression_comp_of_invariant_right S _ B hB, ← hπS,
      ContinuousLinearMap.comp_apply] using h
  · intro x
    have h := orthogonalCompression_apply_integral Sᗮ T
      (fun g : H => π (g : G) ∘L B) (fun g => f (g : G)) hTx x
    simpa only [orthogonal_compression_comp_of_invariant_left S _ B (hπ _), ← hπQ,
      ContinuousLinearMap.comp_apply] using h

end Langlands.RealReductive
