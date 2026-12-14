import Langlands.Covering.KazhdanPatterson.KPFixedCentreLevelTrace
import Langlands.Representation.Character.CornerTrace

/-! # The trace factor of a local Hecke corner -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis Hecke Hecke.HeckeAlgebra
open Analysis.OperatorIdeals TraceFormula.RestrictedTensor

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  (μ : Measure G) [μ.IsHaarMeasure] (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
  {H : Type*} [Group H]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (R : H →* (E →L[ℂ] E)) (j : G →* H) (hn : ∀ g y, ‖R g y‖ = ‖y‖)
  (hc : ∀ y, Continuous fun x => R (j x) y)
  {V : Type*} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}

/-- The integrated action of a local Hecke corner inside the global representation. -/
def kpCornerOperator (a : Corner μ K hK) : E →L[ℂ] E :=
  heckeOperator μ R j hn hc (Character.cornerTestFunction μ K hK a)

theorem kpCornerOperator_apply (a : Corner μ K hK) (y : E) :
    kpCornerOperator μ K hK R j hn hc a y = ∫ x, a x • R (j x) y ∂μ := rfl


theorem kpCornerOperator_level (hρ : IsSmooth ρ) (hs : OccurrencesSeparate R j ρ) :
    IsKPLevelAction (cornerAction μ ρ hρ K hK) (kpCornerOperator μ K hK R j hn hc) := by
  have he (a : Corner μ K hK) (J : V →ₗ[ℂ] E) (hJ : IsOccurrence R j ρ J) (v : V) :
      kpCornerOperator μ K hK R j hn hc a (J v) =
        J (heckeAction μ ρ hρ (Corner.toHeckeAlgebra μ K hK a) v) :=
    heckeOperator_occurrence μ R j hn hc hρ hJ (Character.cornerTestFunction μ K hK a) v
  constructor
  · intro a b
    apply hs
    intro J hJ v
    rw [add_apply, he _ J hJ, he _ J hJ, he _ J hJ,
      map_add, map_add, LinearMap.add_apply, map_add]
  · intro c a
    apply hs
    intro J hJ v
    rw [smul_apply, he _ J hJ, he _ J hJ,
      map_smul, map_smul, LinearMap.smul_apply, map_smul]
  · intro a b
    apply hs
    intro J hJ v
    rw [ContinuousLinearMap.comp_apply, he _ J hJ, he b J hJ, he a J hJ,
      map_mul, map_mul, Module.End.mul_apply]
  · intro a ha
    apply hs
    intro J hJ v
    rw [he _ J hJ, zero_apply]
    let p := heckeAction μ ρ hρ (normalizedIndicator μ K hK)
    have hv : p v ∈ fixedVectors ρ K.toSubgroup := heckeAction_normalizedIndicator_mem μ ρ hρ K hK v
    have h := congrArg (fun z : Module.End ℂ (fixedVectors ρ K.toSubgroup) => (z ⟨_, hv⟩ : V)) ha
    change heckeAction μ ρ hρ (Corner.toHeckeAlgebra μ K hK a) (p v) = 0 at h
    have hm : Corner.toHeckeAlgebra μ K hK a * normalizedIndicator μ K hK =
        Corner.toHeckeAlgebra μ K hK a :=
      mul_normalizedIndicator_of_rightInvariant μ K hK _ (Corner.rightInvariant μ K hK a)
    rw [← hm, map_mul, Module.End.mul_apply, h, map_zero]

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

theorem kpCornerOperator_trace (hρ : IsAdmissible ρ) (hi : ρ.IsIrreducible)
    (hs : OccurrencesSeparate R j ρ) (T : E →L[ℂ] E) (ht : IsTraceClass T)
    (hu : kpCornerOperator μ K hK R j hn hc 1 ∘L T = T)
    (hcomm : ∀ a, T ∘L kpCornerOperator μ K hK R j hn hc a =
      kpCornerOperator μ K hK R j hn hc a ∘L T) (a : Corner μ K hK) :
    operatorTrace (kpCornerOperator μ K hK R j hn hc a ∘L T) =
      Character.distribution μ ρ hρ (Character.cornerTestFunction μ K hK a) *
        kpLevelWeight (fixedVectors ρ K.toSubgroup) T := by
  let := hρ.2 K
  rw [Character.distribution_cornerTestFunction]
  exact (kpCornerOperator_level μ K hK R j hn hc hρ.1 hs).trace
    (exists_cornerAction_eq μ hρ hi K hK) T ht hu hcomm a

end Langlands.KazhdanPatterson
