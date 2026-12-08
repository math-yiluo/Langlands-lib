import Langlands.Covering.CentralCoverWeightedChamberLocalIntegrability
import Langlands.Covering.CentralCoverWeightedRegionDomination
import Langlands.Covering.CentralCoverWeightedPointwiseConvolution
import Langlands.Covering.CentralCoverWeightedSmoothingOperator
import Langlands.Covering.CentralCoverSiegelHilbertSmoothing

/-! # Weighted chamber estimates and smoothing with a rational lift -/

universe u v w w'

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.CentralCover.WithRationalLift

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

section

variable {F : Type u} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine P.X.left]
  [LocallyOfFiniteType G.X.hom]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {σ : rationalSubgroup F G →* E} (hσ : IsRationalLift π σ)

/-- If rational translates reach the open height region, a measurable
representative of finite weighted square integral pulls back to a locally
integrable function for the Haar measure used in covering convolution. -/
def CoverWeightedChamberLocalIntegrabilityStatement : Prop :=
  IsRationalLift π σ →
    CentralCover.CoverWeightedChamberLocalIntegrabilityStatement.{u,v} hK hπ (σ := σ)

theorem coverWeightedChamberLocalIntegrability :
    CoverWeightedChamberLocalIntegrabilityStatement.{u,v} hK hπ (σ := σ) :=
  fun hσ => CentralCover.coverWeightedChamberLocalIntegrability (hK := hK) (hπ := hπ) (hσ := hσ)

end

section

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {σ : rationalSubgroup F G →* E} (hσ : IsRationalLift π σ)

variable {P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine P.X.left]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)

/-- Domination between weighted automorphic measures for Borel height regions
on the base group transfers to the covering quotient with the same constant. -/
def CoverWeightedRegionDominationStatement : Prop :=
  IsRationalLift π σ →
    CentralCover.CoverWeightedRegionDominationStatement.{u,v} hπ (σ := σ) hK

theorem coverWeightedRegionDomination :
    CoverWeightedRegionDominationStatement.{u,v} hπ (σ := σ) hK :=
  fun hσ => CentralCover.coverWeightedRegionDomination (hK := hK) (hπ := hπ) (hσ := hσ)

end

section

variable {F : Type u} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine P.X.left]
  [LocallyOfFiniteType G.X.hom]
  {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {σ : rationalSubgroup F G →* E} (hσ : IsRationalLift π σ)

/-- Polynomial growth of the kernel convolution is controlled by one
exponent for a fixed weight. The exponent is uniform over compact
kernel supports and compact sets of finite components of the base points. -/
def CoverWeightedPointwiseConvolutionStatement : Prop :=
  IsRationalLift π σ →
    CentralCover.CoverWeightedPointwiseConvolutionStatement.{u,v} hK hπ (σ := σ)

theorem coverWeightedPointwiseConvolution :
    CoverWeightedPointwiseConvolutionStatement.{u,v} hK hπ (σ := σ) :=
  fun hσ => CentralCover.coverWeightedPointwiseConvolution (hK := hK) (hπ := hπ) (hσ := hσ)

end

section

variable {F : Type u} [Field F] [NumberField F]
  {G P : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine P.X.left]
  [LocallyOfFiniteType G.X.hom] {p : P ⟶ G} [IsClosedImmersion p.hom.hom.left]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact p K)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {σ : rationalSubgroup F G →* E} (hσ : IsRationalLift π σ)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

/-- A polynomial weight bound and rational reduction with polynomial height
control give a growth threshold for continuous smoothing on the covering. -/
def CoverWeightedSmoothingOperatorStatement : Prop :=
  have := hσ
  CentralCover.CoverWeightedSmoothingOperatorStatement.{u,v,w} hK hπ (σ := σ) rho hsmooth hcalc

theorem coverWeightedSmoothingOperator :
    CoverWeightedSmoothingOperatorStatement.{u,v,w} hK hπ hσ rho hsmooth hcalc :=
  CentralCover.coverWeightedSmoothingOperator (hK := hK) (hπ := hπ) (hσ := hσ)
    (rho := rho) (hsmooth := hsmooth) (hcalc := hcalc)

/-- In a Siegel height region containing every rational representative and its
translates by a finite family of kernel supports, right convolution defines
continuous operators on the weighted Hilbert space. -/
def CoverSiegelHilbertSmoothingStatement : Prop :=
  have := hσ
  CentralCover.CoverSiegelHilbertSmoothingStatement.{u,v,w,w'} hK hπ (σ := σ) rho hsmooth hcalc

theorem coverSiegelHilbertSmoothing :
    CoverSiegelHilbertSmoothingStatement.{u,v,w,w'} hK hπ hσ rho hsmooth hcalc :=
  CentralCover.coverSiegelHilbertSmoothing (hK := hK) (hπ := hπ) (hσ := hσ)
    (rho := rho) (hsmooth := hsmooth) (hcalc := hcalc)

end

end Langlands.Covering.CentralCover.WithRationalLift
