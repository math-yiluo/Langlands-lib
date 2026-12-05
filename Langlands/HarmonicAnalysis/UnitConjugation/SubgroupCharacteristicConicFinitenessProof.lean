import Langlands.HarmonicAnalysis.UnitConjugation.CharacteristicConicFiniteness
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentOrderProof

/-!
# Howe finiteness under an open finite-index subgroup of units

The compact open order supplied by `UnitConjugation.semisimpleIdempotentOrder` satisfies the
subgroup characteristic conic finiteness criterion, giving Howe's finiteness theorem in the
form of `LocalAlgebraSubgroupCharacteristicConicFinitenessStatement`.
-/

namespace Langlands.HarmonicAnalysis

open UnitConjugation

/-- Howe's finiteness theorem for characteristic conic vanishing and invariance under the
subgroup of units in `LocalAlgebraSubgroupCharacteristicConicFinitenessStatement`. -/
theorem localAlgebraSubgroupCharacteristicConicFiniteness.{u, v} :
    LocalAlgebraSubgroupCharacteristicConicFinitenessStatement.{u, v} := by
  intro F _ _ _ _ _
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  intro A _ _ _ _ _ Γ hΓ hIndex _
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : ProperSpace A := FiniteDimensional.proper F A
  let : IsModuleTopology F A := isModuleTopologyOfFiniteDimensional
  obtain ⟨R, hRc, hRo, hRs, hRi⟩ := semisimpleIdempotentOrder F A
  exact subgroupCharacteristicConicFinitenessFromOrder R ⟨hRc, hRo, hRs⟩ hRi Γ hΓ hIndex

end Langlands.HarmonicAnalysis
