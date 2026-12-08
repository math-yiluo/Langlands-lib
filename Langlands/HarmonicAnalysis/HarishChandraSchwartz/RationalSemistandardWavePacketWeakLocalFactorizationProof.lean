import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketRegularizedWeakIntertwiningExpansionProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakLocalFactorizationReductionProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntertwiningLimitProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakPoleDataProof

/-! # The local factorization of the regularized inner integrals: proof -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Haar Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open WeylOrbits WeylSections WeylDescent InvariantComparison

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {hG : IsConnectedReductive G}

variable {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme} {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}
  (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)

set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu
set_option hygiene false in
local notation "Sections" => rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d

variable [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1) (base a ha mu t))
  {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  {ν : cocharacterLattice S}
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  (hi : IsMaximalSplitTorus i)

/-- The local factorization from the intertwining expansion, the right limit and the root
factors. -/
private theorem commonLeviRegularizedWeakLocalFactorization_of_expansion
    (hExp : CommonLeviRegularizedWeakIntertwiningExpansionStatement C hindex Q hK hPK ρ hi) :
    CommonLeviRegularizedWeakLocalFactorizationStatement C hindex Q hK hPK ρ hi :=
  commonLeviRegularizedWeakLocalFactorizationReduction C hindex Q hK hPK ρ hi hExp
    (commonLeviRegularizedWeakPoleData C hindex Q hK hPK ρ hi)
    (commonLeviRegularizedWeakIntertwiningLimit C hindex Q hK hPK ρ hi)

/-- **Waldspurger VI.4.1(ii), pp. 311–313.** Near each orbit point, the common-Levi
regularized weak inner integral admits the local ζ·y factorization, with the value at zero
given by the source-normalized Weyl comparison sum. -/
theorem commonLeviRegularizedWeakLocalFactorization :
    CommonLeviRegularizedWeakLocalFactorizationStatement C hindex Q hK hPK ρ hi :=
  commonLeviRegularizedWeakLocalFactorization_of_expansion C hindex Q hK hPK ρ hi
    (commonLeviRegularizedWeakIntertwiningExpansion C hindex Q hK hPK ρ hi)

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
