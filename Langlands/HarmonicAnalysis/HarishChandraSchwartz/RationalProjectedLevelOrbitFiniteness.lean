import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCuspidalCentralStatements
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalLocalOrbitFiniteness
import Langlands.Representation.Plancherel.UnramifiedCharacters

/-! # Local orbit finiteness from finite projected cuspidal levels -/

noncomputable section

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Plancherel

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

/-- Finite dimensionality of the central projections of the cuspidal levels
for one rational Schwartz realization. -/
def RationalCuspidalProjectedLevelsFiniteAt : Prop :=
  ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (s : T.toGrp ⟶ G),
    IsSplitComponent s → ∀ (μA : Measure (rationalPoints.map s).range) [μA.IsHaarMeasure]
      (χ : unitaryCharacters (rationalPoints.map s).range) (H : OpenSubgroup (rationalPoints G)),
      IsCompact (H : Set (rationalPoints G)) →
        FiniteDimensional ℂ (rationalCuspidalCentralLevelSpan hK hPK ρ μA
          (χ : (rationalPoints.map s).range →ₜ* ℂˣ).toMonoidHom H.toSubgroup)

/-- The local VIII.5 implication from the finite projected levels of a single
closed-height Schwartz realization to VIII.1.2 for the same group. -/
def RationalProjectedLevelOrbitFinitenessStatement : Prop :=
  IsConnectedReductive G → IsMaximalSplitTorus i → IsGenericCocharacter i ν →
    IsClosedSubgroup ρ → RationalCuspidalProjectedLevelsFiniteAt hK hPK ρ →
    haveI := isAffine_of_isAffineHom G.X.hom
    RationalLocalDiscreteSeriesOrbitFinitenessStatement.{u, uV} G

end Langlands.HarishChandraSchwartz
