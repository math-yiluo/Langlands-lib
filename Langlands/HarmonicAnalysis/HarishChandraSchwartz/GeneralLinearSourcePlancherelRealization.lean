import Langlands.HarmonicAnalysis.HarishChandraSchwartz.GeneralLinearSourcePlancherel
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardDegreeZeroKernel
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardThetaFixed
import Langlands.GroupScheme.Rational.SemistandardSpectralFiberFinitenessProof

/-! # The Plancherel formula on a realized Schwartz space for `GL_n` -/

noncomputable section

universe u uV

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.GroupScheme Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz

open RationalSemistandard

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

namespace RationalSourceFourierData

attribute [local instance] dim_nonempty centerTorus_affine centerNormal rangeNormal
  quotientMeasurable quotientBorel quotientHaar_haar quotientHaar_inv

set_option maxRecDepth 4096 in
/-- The synthesis and Fourier inversion conclusions and the spectral finiteness
at a single set of source-normalized data. -/
def PlancherelStatement {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (s : RationalSourceFourierData.{u, uV} G) : Prop :=
  haveI := FourierInversion.sourceAmbientHaar_isMulRightInvariant s.reductive s.compact_isCompact
  let κ := GlobalSynthesis.invariantSynthesis s.reductive s.centerInclusion s.splitComponent
    s.quotientHaar s.compactData s.comparison.presentation s.finiteIndex s.packets s.compact
    s.compact_isCompact s.comparison s.maximal semistandardSpectralFiberFiniteness
    s.compact_isCompact s.iwasawa s.embedding s.schwartzMembership s.generic s.special
    s.compactData_compact s.packets_compact
  Function.Bijective κ ∧
    (∀ ψ' ψ, HarishChandraSchwartz.pairing
      (RationalDynamicSource.ambientHaar s.compact s.compact_isCompact) (κ ψ') (κ ψ) =
        GlobalForm.invariantGlobalForm s.reductive s.centerInclusion s.splitComponent s.quotientHaar
          s.compactData s.comparison.presentation s.finiteIndex s.packets s.compact
          s.compact_isCompact s.comparison ψ' ψ) ∧
    (∀ ψ, s.fourierFamily (κ ψ) = ψ.val.val) ∧
    FourierInversion.FourierInversionStatement s.reductive s.maximal s.generic s.compact_isCompact
      s.iwasawa s.embedding s.squareIntegrableWeight s.centerInclusion s.splitComponent
      s.quotientHaar s.compactData s.normalization s.tempered s.comparison s.finiteIndex s.packets
      s.compact s.compact_isCompact s.schwartzMembership s.special s.compactData_compact
      s.packets_compact ∧
    FourierInversion.CharacterInversionStatement s.reductive s.maximal s.generic s.compact_isCompact
      s.iwasawa s.embedding s.squareIntegrableWeight s.centerInclusion s.splitComponent
      s.quotientHaar s.compactData s.tempered s.comparison s.finiteIndex s.packets s.compact
      s.compact_isCompact ∧
    AllLeviOrbitFiniteness.{u, uV} (i := s.iT) ∧
    ∀ H : CompactOpenSubgroup (rationalPoints G),
      (rationalSemistandardThetaFixed.{u, uV} s.centerInclusion s.splitComponent s.quotientHaar
        H.toSubgroup).Finite

end RationalSourceFourierData

set_option maxRecDepth 4096 in
/-- At the diagonal torus and the standard integral compact of `GL_n`,
there exist source-normalized data on which all the indicated conclusions
hold. Discrete-series orbit finiteness also holds for `GL_n` itself. -/
def GeneralLinearSourcePlancherelRealizationStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ)
    (ν : cocharacterLattice
      (splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift (Fin n)))),
    StrictAnti (GeneralLinear.cocharacterCoordEquiv (Fin n) F ν) →
    let G := GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
    haveI : LocallyOfFiniteType G.X.hom :=
      have := (isConnectedReductive_generalLinear F (Fin n)).smooth
      inferInstance
    haveI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    ∃ (s : RationalSourceFourierData.{u, uV} G)
      (hS : s.torus = splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift (Fin n))),
      (hS ▸ s.iT) = GeneralLinear.diagonalTorus (Fin n) (CommRingCat.of F) ∧
      (hS ▸ s.nuT) = ν ∧
      s.compact.toSubgroup =
        (GeneralLinear.standardIntegralModel ↥𝒪[F] F (Fin n)).integralPoints ∧
      WeakExpansion.IsSpecialVertexCompact s.nuT s.maximal s.compact ∧
      RationalLocalDiscreteSeriesOrbitFinitenessStatement.{u, uV} G ∧
      s.PlancherelStatement

/-- The universal statement at the integral compact and the orbit finiteness
theorem give the conclusions on realized source data for `GL_n`. -/
def GeneralLinearSourcePlancherelRealizationReductionStatement : Prop :=
  GeneralLinearSourcePlancherelStatement.{u, uV} →
  RationalDiscreteSeriesOrbitFinitenessStatement.{u, uV} →
  GeneralLinearSourcePlancherelRealizationStatement.{u, uV}

end Langlands.HarishChandraSchwartz
