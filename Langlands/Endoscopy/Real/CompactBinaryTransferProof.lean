import Langlands.Endoscopy.Real.CompactBinaryTransferStatement
import Langlands.Endoscopy.Real.CompactBinaryFactorProof
import Langlands.Endoscopy.Real.CompactBinaryOrbitalProof

/-! # Normalized transfer from the compact binary group to the point -/

open MeasureTheory MeasureTheory.Measure

namespace Langlands.Endoscopy.Real

open EvenOrthogonal CompactBinary QuotientIntegration

/-- The compact binary character identity on all matching tests is equivalent
to synchronization for any Haar measure on the point. -/
theorem compactBinaryTransfer : CompactBinaryTransferStatement := by
  refine ⟨compactBinaryFactor.1, ?_⟩
  intro d hd a ha
  have hr : Real.sqrt (-d.val) ^ 2 = -d.val := Real.sq_sqrt (neg_nonneg.mpr hd.le)
  obtain ⟨e, he, hcomparison⟩ := compactBinaryOrbital d hd a ha
  refine ⟨e, he, ?_⟩
  intro φ hφ
  obtain ⟨hsign, hpoint⟩ := hcomparison φ hφ
  refine ⟨hsign, ?_⟩
  intro _ _ _ _ t _ _ _ _ μ _ κ _
  have : Finite (stabilizer t) := he.stabilizer_finite hr t
  constructor
  · obtain ⟨ρ, hρ, hprob, hright, _⟩ := he.quotient_exists t μ hr
    let η := κ Set.univ • ρ
    have hη : IsHaarMeasure η :=
      IsHaarMeasure.smul ρ (NeZero.ne (κ Set.univ)) (measure_ne_top κ _)
    refine ⟨η, hη, inferInstance, (he.synchronized_iff t hr η κ).mpr ?_, ?_⟩
    · simp [η, measureReal_def]
    have : T2Space (special 0 d) := e.toHomeomorph.t2Space
    have : SecondCountableTopology (special 0 d) := e.symm.toHomeomorph.secondCountableTopology
    have : CompactSpace (special 0 d) := he.compact
    have : IsMulRightInvariant (μ.map e) := by
      apply (forall_measure_preimage_mul_right_iff _).mp
      intro x A _
      rw [show (fun y => y * x) = (fun y => x * y) from funext fun y => real_commute e y x,
        measure_preimage_mul]
    exact compatibleMeasureExists (stabilizer t)
      (by rw [he.stabilizer_eq hr]; exact ((Set.finite_singleton _).insert _).isClosed) (μ.map e) η
  intro η _ _ ν hν s hs u P _
  constructor
  · intro f hf
    refine ⟨?_, existsUnique_matchesPoint (nonsplit_sign hd a ha) u φ s hs P e t ν f⟩
    exact (integrable_fun_smul_iff (measureReal_univ_ne_zero (μ := η)) _).mp
      (he.quotient_scaled t μ η ν hr hν f hf).1
  · have hscalar := ((hpoint t μ).2 η ν hν).1 s hs (κ.real Set.univ : ℂ)
    rw [transferIdentity_iff, hscalar, he.synchronized_iff t hr]
    exact ⟨fun h => (Complex.ofReal_injective h).symm, fun h => congrArg Complex.ofReal h.symm⟩

end Langlands.Endoscopy.Real
