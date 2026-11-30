import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalProjectedLevelOrbitFiniteness
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.CentralProjectionFamily
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalDiscreteCoefficientCuspLift
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSchwartzConstantTermConvergenceProof

/-! # The local orbit-finiteness step of VIII.5 -/

noncomputable section

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Plancherel
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.HarishChandraSchwartz

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {ν : cocharacterLattice S}
  {K : OpenSubgroup (rationalPoints G)} (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
/-- Same-level cuspidal lifts put the discrete-series coefficients in the
finite projected levels, giving VIII.1.2 for this group. -/
theorem rationalLocalOrbitFiniteness_of_finiteProjectedLevels :
    RationalProjectedLevelOrbitFinitenessStatement.{u, uV} hK hPK ρ := by
  intro hG hi hν hρ hfinite T s hs
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let : NonarchimedeanGroup (rationalPoints G) := rationalPoints_nonarchimedeanGroup G
  let A := (rationalPoints.map s).range
  let : A.Normal := A.normal_of_le_center hs.isCentralSplitTorus.isCentral.range_le_center
  let : MeasurableSpace (rationalPoints G ⧸ A) := borel _
  intro mu _ H hHo hHc
  have hAc : IsClosed (A : Set (rationalPoints G)) := isClosed_range_splitComponent G s hs
  let : LocallyCompactSpace A := hAc.locallyCompactSpace
  let μA : Measure A := Measure.haar
  refine finite_rationalDiscreteSeriesFixedOrbits_of_finiteDimensional G s mu hG hs
    ⟨H, hHo⟩ hHc (fun χ hχc hχu _ => ?_)
  let χ₀ : unitaryCharacters A := ⟨⟨χ, hχc⟩, hχu⟩
  refine ⟨rationalCuspidalCentralLevelSpan hK hPK ρ μA χ H,
    hfinite T s hs μA χ₀ ⟨H, hHo⟩ hHc, ?_⟩
  intro ω hω f hf hHf
  exact Submodule.subset_span
    (DiscreteCoefficientCuspLift.rationalCuspidalFixedCoefficientLifting_of_joint.{u, uV}
      BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence
      rationalSchwartzConstantTermConvergence F G hG S i hi ν hν K hK hPK N ρ hρ
      T s hs μA mu χ hχc (isUnitaryCharacter_of_mem_unitaryCharacters χ₀) ⟨H, hHo⟩ hHc
      ω hω f hf hHf)

end Langlands.HarishChandraSchwartz
