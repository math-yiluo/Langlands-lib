import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCuspidalUnitAssembly
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSplitCenterHeightProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalXiUpperBoundProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalXiSquareIntegrableOfUpperBound
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCuspidalConjugationIntegrabilityProof
import Langlands.Representation.CuspidalSupport.RationalCuspidalInertiaDecompositionReduction

/-! # Proposition VIII.4.1 from a degree-zero operator alone

The module `RationalCuspidalUnitAssembly` derives both conclusions of Proposition VIII.4.1 for
one group from an operator with the degree-zero laws (`IsRationalDegreeZeroOperator`) and four
closed statements: the split-centre heights, Lemma II.1.5, the special-vertex compact inputs and
Corollary VIII.3.2. This module applies the Library's proofs of those four statements. The
operator is then the only premise: for one group with its structural data, the existence of a
Haar measure and an operator with the degree-zero laws gives both conclusions for every split
component, central Haar measure, continuous unitary character and compact open subgroup.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology Langlands.Plancherel
open Langlands.Aubert.General Langlands.BruhatTits.SpecialCompact

namespace Langlands.HarishChandraSchwartz

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace

section Rational

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {i : S.toGrp ⟶ G} {ν : cocharacterLattice S} {s : T.toGrp ⟶ G}
  {K : OpenSubgroup (rationalPoints G)}
  (hKc : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) (K : Subgroup (rationalPoints G)))
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))

/-- **Proposition VIII.4.1 for one group, from a degree-zero operator and no other premise.**
Let `G` be connected reductive with the structural data of
`RationalCuspidalCentralProjectionFiniteStatement`, `μG` a Haar measure on `G(F)` and `P` an
operator on the actual rational Schwartz space with the degree-zero laws for `μG`. Then for
every Haar measure `muA` on `A_G(F)`, every continuous unitary character `χ` and every compact
open subgroup `H`, the actual central level span equals the raw level image and is finite
dimensional. -/
theorem IsRationalDegreeZeroOperator.centralProjectionFinite
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    (hρ : IsClosedSubgroup ρ) (hs : IsSplitComponent s)
    {μG : Measure (rationalPoints G)} [μG.IsHaarMeasure]
    {P : RationalSchwartzSpace hKc hPK ρ →ₗ[ℂ] RationalSchwartzSpace hKc hPK ρ}
    (hP : IsRationalDegreeZeroOperator hKc hPK ρ μG P)
    (muA : Measure (rationalPoints.map s).range) [muA.IsHaarMeasure]
    (χ : (rationalPoints.map s).range →* ℂˣ) (hχc : Continuous χ) (hχ : IsUnitaryCharacter χ)
    (H : OpenSubgroup (rationalPoints G)) (hHc : IsCompact (H : Set (rationalPoints G))) :
    (rationalCuspidalCentralLevelSpan hKc hPK ρ muA χ H.toSubgroup :
        Set (rationalPoints G → ℂ)) =
        rationalCuspidalCentralLevelImage hKc hPK ρ muA χ H.toSubgroup ∧
      FiniteDimensional ℂ (rationalCuspidalCentralLevelSpan hKc hPK ρ muA χ H.toSubgroup) :=
  hP.centralLevelSpan_eq_image_and_finiteDimensional hKc hPK ρ rationalSplitCenterHeight.{u}
    (rationalXiSquareIntegrable_of_upperBound rationalXiUpperBound.{u})
    (CuspidalSupport.rationalSpecialVertexCompactInputs_of_jointBasis.{u}
      jointSpecialCompactBasisExistence.{u})
    rationalCuspidalConjugationIntegrability.{u} hG hi hν hρ hs muA χ hχc hχ H hHc

end Rational

/-- **Proposition VIII.4.1 at each group carrying a degree-zero operator.** For every
structural choice of `RationalCuspidalCentralProjectionFiniteStatement` up to the closed matrix
representation: if there are a Haar measure `μG` on `G(F)` and a complex-linear operator `P` on
the actual rational Schwartz space with the degree-zero laws for `μG`
(`IsRationalDegreeZeroOperator`), then for every split component `s`, Haar measure `muA` on
`A_G(F)`, continuous unitary character `χ` and compact open subgroup `H`, the carrier of the
actual central level span is the raw central-integral level image and the span is finite
dimensional over `ℂ`. The operator is a premise for this one group only. -/
def RationalDegreeZeroOperatorCentralFiniteStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ (S : CommGroupScheme (Spec (CommRingCat.of F))) (i : S.toGrp ⟶ G),
      IsMaximalSplitTorus i →
    ∀ ν : cocharacterLattice S, IsGenericCocharacter i ν →
    ∀ (K : OpenSubgroup (rationalPoints G))
      (hKc : IsCompact (K : Set (rationalPoints G)))
      (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
      (N : ℕ) [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N)), IsClosedSubgroup ρ →
    (∃ μG : Measure (rationalPoints G), μG.IsHaarMeasure ∧
      ∃ P : RationalSchwartzSpace hKc hPK ρ →ₗ[ℂ] RationalSchwartzSpace hKc hPK ρ,
        IsRationalDegreeZeroOperator hKc hPK ρ μG P) →
    ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (s : T.toGrp ⟶ G), IsSplitComponent s →
    ∀ (muA : Measure (rationalPoints.map s).range) [muA.IsHaarMeasure]
      (χ : (rationalPoints.map s).range →* ℂˣ), Continuous χ → IsUnitaryCharacter χ →
    ∀ H : OpenSubgroup (rationalPoints G), IsCompact (H : Set (rationalPoints G)) →
      (rationalCuspidalCentralLevelSpan hKc hPK ρ muA χ H.toSubgroup :
        Set (rationalPoints G → ℂ)) =
          rationalCuspidalCentralLevelImage hKc hPK ρ muA χ H.toSubgroup ∧
      FiniteDimensional ℂ (rationalCuspidalCentralLevelSpan hKc hPK ρ muA χ H.toSubgroup)

/-- Proof of `RationalDegreeZeroOperatorCentralFiniteStatement`: choose the operator and apply
`IsRationalDegreeZeroOperator.centralProjectionFinite`. -/
theorem rationalDegreeZeroOperatorCentralFinite :
    RationalDegreeZeroOperatorCentralFiniteStatement.{u} := by
  intro F _ _ _ _ G _ _ hG S i hi ν hν K hKc hPK N _ ρ hρ hdeg T s hs muA _ χ hχc hχ H hHc
  obtain ⟨μG, hμG, P, hP⟩ := hdeg
  exact hP.centralProjectionFinite hKc hPK ρ hG hi hν hρ hs muA χ hχc hχ H hHc

/-- **Proposition VIII.4.1 from the existence of degree-zero operators.** If every structural
choice carries a Haar measure and an operator with the degree-zero laws
(`RationalDegreeZeroOperatorExistenceStatement`), then
`RationalCuspidalCentralProjectionFiniteStatement` holds. -/
theorem RationalDegreeZeroOperatorExistenceStatement.rationalCuspidalCentralProjectionFinite
    (hdeg : RationalDegreeZeroOperatorExistenceStatement.{u}) :
    RationalCuspidalCentralProjectionFiniteStatement.{u} := by
  intro F _ _ _ _ G _ _ hG S i hi ν hν K hKc hPK N _ ρ hρ
  exact rationalDegreeZeroOperatorCentralFinite.{u} F G hG S i hi ν hν K hKc hPK N ρ hρ
    (hdeg F G hG S i hi ν hν K hKc hPK N ρ hρ)

end Langlands.HarishChandraSchwartz
