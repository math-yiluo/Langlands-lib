import Langlands.BaseChange.TwistedCharacter.CyclicDescendedDensityFromFourier
import Langlands.HarmonicAnalysis.UnitConjugation.CharacteristicConicFiniteness
import Langlands.HarmonicAnalysis.UnitConjugation.ConjugationDomainProof
import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentOrderProof

/-! # Characteristic Howe data for the local semisimple algebras -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Set

/-- The unit characteristic sublevel has compact conjugacy containment and the
characteristic conic restrictions are finite-dimensional on sufficiently large lattices. -/
theorem localAlgebraCharacteristicHoweData.{u, v} : LocalAlgebraCharacteristicHoweDataStatement.{u, v} := by
  intro F _ _ _ _ _ A _ _ _ _ _
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : ProperSpace A := FiniteDimensional.proper F A
  let : IsModuleTopology F A := isModuleTopologyOfFiniteDimensional
  refine ⟨?_, ?_⟩
  · obtain ⟨K, hK, hConj⟩ := ConjugationDomain.exists_isCompact_conj_of_integral F A
    refine ⟨K, hK, fun x hx => ?_⟩
    obtain ⟨u, hu⟩ := hConj x (Algebra.lmul F A x).charpoly (LinearMap.charpoly_monic _)
      (norm_charpoly_coeff_le_one_of_characteristicSize x hx) (ConjugationDomain.aeval_charpoly_lmul F x)
    have h := conjugationHomeomorph_mem_conjugationSaturation u⁻¹ hu
    rwa [← conjugationHomeomorph_symm, Homeomorph.symm_apply_apply] at h
  · obtain ⟨R, hRc, hRo, hRs, hRi⟩ := semisimpleIdempotentOrder F A
    exact characteristicConicFinitenessFromOrder R ⟨hRc, hRo, hRs⟩ hRi

end Langlands.HarmonicAnalysis.UnitConjugation
