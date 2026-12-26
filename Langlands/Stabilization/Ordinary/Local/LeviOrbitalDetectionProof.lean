import Langlands.Stabilization.Ordinary.Local.LeviOrbitalDetection
import Langlands.Stabilization.Ordinary.Local.LeviCentralApproachProof
import Langlands.Stabilization.Ordinary.Local.OrbitalShiftContinuityProof
import Langlands.Stabilization.Ordinary.Local.CentralOrbitalDetectionProof
import Langlands.GroupScheme.Rational.ParabolicLeviRealization
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.Dynamic.GeometricUnipotentRadicalProof
import Langlands.GroupScheme.Rational.SplitRankTransport

/-! # Proof of detection by ambient strongly regular points -/

open CategoryTheory Langlands.GroupScheme

set_option autoImplicit false
universe s

namespace Langlands.Stabilization.Ordinary.Local

theorem leviOrbitalDetection : LeviOrbitalDetectionStatement.{s} := by
  intro F _ _ v H G j hlevi m hc hm Y _ p hp c
  refine (centralOrbitalDetection.{s}).1 F v H m hc hm
    (orbitalShiftContinuity F v H m hc) Y p _ (leviCentralApproach F v H G j ?_ Y p hp) c
  intro i
  obtain ⟨P, q, l, hq, hl, he⟩ := hlevi i
  obtain ⟨χ, _, hχ⟩ := DynamicLeviConjugacy.exists_cocharacter_parabolic_levi
    parabolicDynamic dynamicGeometricUnipotentRadical (G i).reductive hq hl
  rw [← he]
  have := (hl.isClosedSubgroup.comp hq.isClosedSubgroup).mono
  exact ⟨χ, Over.mono_of_mono_left _, hχ⟩

end Langlands.Stabilization.Ordinary.Local
