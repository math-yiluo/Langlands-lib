import Langlands.Representation.RealReductive.FiniteDimensionalTwistedCasimir
import Langlands.Representation.RealReductive.TwistedCasimirTraceInductionStatement
import Langlands.Analysis.OperatorTraceFiniteCompression
import Langlands.TraceFormula.IsotypicTrace.OccurrenceTrace

/-! # Reduction of twisted traces to scalar Casimir actions -/

namespace Langlands.RealReductive

open Langlands.Analysis.OperatorIdeals
open Langlands.TraceFormula.IsotypicTrace (operatorTrace_eq_linearMap_trace)
open scoped InnerProductSpace

set_option autoImplicit false

universe u v w

private theorem twistedTrace_split {G : Type v} [Group G] [TopologicalSpace G]
    (F : HilbertRepresentation.{v, w} G) [FiniteDimensional ℂ F.Space]
    (S : Submodule ℂ F.Space) (hS : ∀ g x, x ∈ S → F.action g x ∈ S)
    (θ : F.Space →L[ℂ] F.Space) (hθ : ∀ x, x ∈ S → θ x ∈ S) :
    let L := F.invariantSubspace S hS
    let Q := F.orthogonalQuotient S hS
    (fun g => LinearMap.trace ℂ F.Space (F.action g ∘L θ).toLinearMap) =
      (fun g => LinearMap.trace ℂ L.Space (L.action g ∘L orthogonalCompression S θ).toLinearMap) +
      (fun g => LinearMap.trace ℂ Q.Space (Q.action g ∘L orthogonalCompression Sᗮ θ).toLinearMap) := by
  intro L Q
  funext g
  have hL : orthogonalCompression S (F.action g ∘L θ) = L.action g ∘L orthogonalCompression S θ := by
    apply ContinuousLinearMap.ext
    intro x
    apply Subtype.ext
    rw [subtype_orthogonalCompression_apply S (F.action g ∘L θ) (fun y => hS g (θ y.val) (hθ _ y.property))]
    change F.action g (θ x.val) = F.action g (orthogonalCompression S θ x).val
    rw [subtype_orthogonalCompression_apply S θ (fun y => hθ _ y.property)]
  have hQ : orthogonalCompression Sᗮ (F.action g ∘L θ) = Q.action g ∘L orthogonalCompression Sᗮ θ := by
    apply ContinuousLinearMap.ext
    intro x
    exact F.orthogonalQuotient_projection_intertwines S hS g (θ x.val)
  have he := (operatorTrace_orthogonalCompression_add S (F.action g ∘L θ)
    (isTraceClass_of_finiteDimensional _)).2.2
  rw [operatorTrace_eq_linearMap_trace, operatorTrace_eq_linearMap_trace,
    operatorTrace_eq_linearMap_trace, hL, hQ] at he
  exact he

set_option maxHeartbeats 800000 in
/-- Induction by taking a nonzero twist-stable Casimir eigenspace and then the quotient. -/
theorem twistedCasimirTraceInduction : TwistedCasimirTraceInductionStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R τ D hExp B hBD N Y s hY hAdapted hΩ P h0 hAdd hScalar F hF
  generalize hd : Module.finrank ℂ F.Space = n
  induction n using Nat.strong_induction_on generalizing F with
  | h n ih =>
    intro θ hθ hθ2
    cases subsingleton_or_nontrivial F.Space with
    | inl h =>
      have he : (fun g => LinearMap.trace ℂ F.Space (F.action g ∘L θ).toLinearMap) = 0 := by
        funext g
        rw [show (F.action g ∘L θ).toLinearMap = 0 from Subsingleton.elim _ _, map_zero]
        rfl
      rwa [he]
    | inr h =>
      obtain ⟨S, hS, hne, hθS, z, hz⟩ :=
        exists_twistedCasimir_subspace τ D hExp hBD hAdapted F θ hθ hY hΩ
      let L := F.invariantSubspace S hS
      let Q := F.orthogonalQuotient S hS
      let : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hne
      let : Nontrivial L.Space := inferInstanceAs (Nontrivial S)
      let : FiniteDimensional ℂ L.Space := inferInstanceAs (FiniteDimensional ℂ S)
      let : FiniteDimensional ℂ Q.Space := inferInstanceAs (FiniteDimensional ℂ Sᗮ)
      have hθ' (g : G) (x : F.Space) : θ (F.action g x) = F.action (τ.toMulEquiv g) (θ x) :=
        DFunLike.congr_fun (hθ g) x
      have hθ2' (x : F.Space) : θ (θ x) = x := DFunLike.congr_fun hθ2 x
      have hl := invariantSubspace_compression_twist F S hS τ.toMulEquiv.toMonoidHom θ hθ' hθ2' hθS
      have hq := orthogonalQuotient_compression_twist F S hS τ.toMulEquiv.toMonoidHom θ hθ' hθ2' hθS
      have hlt : Module.finrank ℂ Q.Space < n := by
        change Module.finrank ℂ Sᗮ < n
        rw [← hd, ← S.finrank_add_finrank_orthogonal]
        exact Nat.lt_add_of_pos_left Module.finrank_pos
      rw [twistedTrace_split F S hS θ hθS]
      apply hAdd
      · exact hScalar L inferInstance (orthogonalCompression S θ)
          (fun g => ContinuousLinearMap.ext (hl.1 g)) (ContinuousLinearMap.ext hl.2)
          z hz (exists_character_of_scalarCasimir L hΩ z hz)
      · exact ih _ hlt Q inferInstance rfl (orthogonalCompression Sᗮ θ)
          (fun g => ContinuousLinearMap.ext (hq.1 g)) (ContinuousLinearMap.ext hq.2)

end Langlands.RealReductive
