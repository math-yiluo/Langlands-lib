import Langlands.HarmonicAnalysis.UnitConjugation.CocompactOrbitalMeasure
import Langlands.HarmonicAnalysis.UnitConjugation.KernelFlagModulus
import Langlands.HarmonicAnalysis.UnitConjugation.KernelFlagQuotientCompact
import Langlands.HarmonicAnalysis.UnitConjugation.NilpotentOrbitalConvergenceStatement
import Langlands.BaseChange.WeylTorusNormChart

/-! # Absolute convergence of nilpotent orbital integrals -/

noncomputable section

namespace Langlands.HarmonicAnalysis

open MeasureTheory MeasureTheory.Measure QuotientIntegration UnitConjugation

universe u v

/-- Nilpotent orbital integrals for the unit group of a local semisimple algebra are
absolutely convergent for a compatible quotient measure. -/
theorem lieAlgebraNilpotentOrbitalConvergence : LieAlgebraNilpotentOrbitalConvergenceStatement.{u, v} := by
  intro F _ _ _ _ _ A _ _ _ _ _ _ _ _
  let : IsTopologicalRing A := IsModuleTopology.isTopologicalRing F A
  intro x hx
  obtain ⟨m, hm⟩ := hx
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : NormedRing A := BaseChange.finiteAlgebraNormedRing F A
  let : NormedAlgebra F A := BaseChange.finiteAlgebraNormedAlgebra F A
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space A := t2Space_of_finiteDimensional F A
  let : LocallyCompactSpace A := locallyCompactSpace_of_finiteDimensional F A
  let : MeasurableSpace A := borel A
  let : BorelSpace A := ⟨rfl⟩
  let : LocallyCompactSpace Aˣ :=
    (BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)).locallyCompactSpace
  obtain ⟨R, _, _, _, hR⟩ := semisimpleIdempotentOrder F A
  obtain ⟨e, _, h⟩ := exists_isKernelFlagSplitting R hR hm
  let P := kernelFlagUnitGroup F x
  let V := kernelFlagStrict F x
  let O := kernelFlagOrbit F x
  have hP : IsClosed (P : Set Aˣ) := isClosed_kernelFlagUnitGroup F x
  have hV : IsClosed (V : Set A) := isClosed_kernelFlagStrict F x
  have hO : IsOpen O := isOpen_kernelFlagOrbit h
  let : LocallyCompactSpace P := hP.locallyCompactSpace
  let : CompactSpace (LeftQuotient P) := compactSpace_kernelFlagQuotient F hm
  let : LocallyCompactSpace V := hV.locallyCompactSpace
  let μV : Measure V := addHaar
  have hOne : O.Nonempty := ⟨⟨x, mem_kernelFlagStrict_self F x⟩,
    (1 : P), conjugationHomeomorph_one x⟩
  have hOrb : ∀ y ∈ O, (y : A) ∈ conjugationSaturation ({x} : Set A) := by
    rintro y ⟨p, hp⟩
    exact mem_conjugationSaturation_iff.mpr ⟨p.val, x, Set.mem_singleton x, hp⟩
  obtain ⟨mν, bν, μG, hG, hGR, μH, hH, hHR, ν, hν⟩ := exists_compatibleOrbitalMeasure F x
  let : MeasurableSpace (LeftQuotient (conjugationCentralizer x)) := mν
  let : BorelSpace (LeftQuotient (conjugationCentralizer x)) := bν
  let : μG.IsHaarMeasure := hG
  let : μG.IsMulRightInvariant := hGR
  let : μH.IsHaarMeasure := hH
  let : μH.IsMulRightInvariant := hHR
  refine ⟨mν, bν, μG, hG, μH, hH, hHR, ν, hν, ?_⟩
  exact orbitalIntegralConverges_of_cocompactSlice (F := F) x P hP (V : Set A) hV O hO hOne hOrb
    (kernelFlagStrictHomeomorph F x) (fun _ _ => rfl) μV
    (fun p => map_kernelFlagOrbitHaar F h hO p μV) μG μH ν hν

end Langlands.HarmonicAnalysis
