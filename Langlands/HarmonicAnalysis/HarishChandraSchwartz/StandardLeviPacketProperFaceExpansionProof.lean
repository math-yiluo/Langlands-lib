import Langlands.HarmonicAnalysis.HarishChandraSchwartz.StandardLeviPacketRankAssembly
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSpecialPacketCompact
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalLowerPacketDensityExistenceProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeakExpansionProof

/-! # Proper-face expansion and the all-rank standard-Levi packet theorem -/

noncomputable section

set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Plancherel Langlands.Aubert.General Langlands.BruhatTits.SpecialCompact
open Langlands.Plancherel.DynamicOppositeCanonicalScalar
open Langlands.Plancherel.DynamicOppositeStandardIntertwining
open Langlands.Plancherel.RationalDynamicSource

namespace Langlands.HarishChandraSchwartz

open RationalPointFamily WeakExpansion

attribute [local instance]
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsTopologicalGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarLocallyCompactSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2
  rationalWeightsIsAffine rationalWeightsTopology rationalWeightsTopologicalGroup
  rationalWeightsT2Field rationalWeightsLocallyCompact rationalWeightsMeasurableSpace
  rationalWeightsBorelSpace rationalInducedSecondCountable rationalInducedT2
  rationalInducedNonarchimedean
  LowerPacket.lowerPacketLeviAffineHom LowerPacket.lowerPacketLeviFiniteType

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local instance properFaceExpansionLeviAffine {S : CommGroupScheme (Spec (CommRingCat.of F))}
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (i : S.toGrp ⟶ G) (ν : cocharacterLattice S) (J : Set (characterLattice S)) :
    IsAffine (Standard.leviScheme i ν J).X.left :=
  isAffine_of_isAffineHom (Standard.leviScheme i ν J).X.hom

local instance properFaceExpansionLeviTopology {S : CommGroupScheme (Spec (CommRingCat.of F))}
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    (i : S.toGrp ⟶ G) (ν : cocharacterLattice S) (J : Set (characterLattice S)) :
    TopologicalSpace (rationalPoints (Standard.leviScheme i ν J)) :=
  rationalPointTopology F (Standard.leviScheme i ν J).X

set_option hygiene false in
local notation "𝐋" => Standard.leviScheme i ν (rootSet i ν I)
set_option hygiene false in
local notation "𝐌" => {x : rationalPoints G //
  @Membership.mem (rationalPoints G) (Subgroup (rationalPoints G)) _
    (standardLeviPoints i ν (rootSet i ν I)) x}
set_option hygiene false in
local notation "CM" => rationalLeviSplitCenter I s
set_option hygiene false in
local notation "hCM" => rationalLeviSplitCenter_le_center I s hs
set_option hygiene false in
local notation "Aπ" => SmoothRep.pullback (standardLeviDynamicHomeomorph hG hi hν I hζ) π.obj

section AtCompact

variable {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {ν : cocharacterLattice S}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (I : Finset (SimpleRoot i ν))
  {ζ : cocharacterLattice S} (hζ : IsStandardCocharacter i ν (rootSet i ν I) ζ)
  {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (s : T.toGrp ⟶ 𝐋) (hs : IsSplitComponent s)
  [(CM).Normal]
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := 𝐌))
  [MeasurableSpace (𝐌 ⧸ CM)] [BorelSpace (𝐌 ⧸ CM)]
  (mu : Measure (𝐌 ⧸ CM)) [mu.IsHaarMeasure]
  (hsq : IsSquareIntegrableModCentralSubgroup CM hCM π.obj.representation mu)
  (hRefl : RelativeRootReflectionExistenceStatement.{u})
  (hCST : CentralSplitTorusCharacterStatement.{u})
  (P : DynamicInducedOrbit.DensityPackage i ζ hRefl hCST hG Aπ)
  {L : OpenSubgroup (rationalPoints G)} (hLc : IsCompact (L : Set (rationalPoints G)))
  (hPL : IsIwasawaPair (standardParabolicPoints i ν ∅) L.toSubgroup)

set_option hygiene false in
local notation "PG" => upperDensityAtPacketCompact hG hi hν I hζ hLc hPL π hRefl hCST P

set_option hygiene false in
local notation "index[" J "]" => WeylIndex i ν (rootSet i ν I) (rootSet i ν J)

set_option maxHeartbeats 4000000 in
/-- At a special vertex compact, every proper face has lower density packages at
the literal compact intersection, and the weighted pointwise expansion holds for
them. -/
theorem standardLeviPacketProperFaceExpansionAt_of_special
    (hspecial : IsSpecialVertexCompact ν hi L) :
    StandardLeviPacketProperFaceExpansionAt hG hi hν I hζ s hs π mu hsq
      hRefl hCST P hLc hPL := by
  classical
  intro I' ζ' hζ' A qA hA R _ _
  have hFactors := standardLeviDynamicIwasawaAt_of_minimal i ν L.toSubgroup hG hi hν
    (standardLeviIwasawaFactorsAt_and_weylRepresentatives_of_special hG hi hν hspecial hPL).1
  have hPackages (w : index[I']) :
      ∃ PM : LowerDensityPackage hG hi hν I I' hζ (R.normalizer w) (R.levi_le w) π hRefl hCST,
      PM.K.toSubgroup = leviSchemeCompact L.toSubgroup i ν (rootSet i ν I') :=
    lowerPacketDensityAtCompact hG hi hν I I' hζ (R.normalizer w) (R.levi_le w) π
      (K := L) (a := s) (ha := hs) (mu := mu) hRefl hCST hLc hsq hFactors
  choose PM hPM using hPackages
  exact ⟨PM, hPM, weightedWeakExpansion hG hi hν I I' hζ hζ' hLc hPL s hs π mu hsq
    hRefl hCST PG hA R PM⟩

end AtCompact

set_option maxHeartbeats 4000000 in
/-- The proper-face input of the rank induction holds at every special vertex
compact. -/
theorem standardLeviPacketProperFaceExpansion :
    StandardLeviPacketProperFaceExpansionStatement.{u,uV} (F := F) := by
  intro S G _ _ i ν hG hi hν I ζ hζ T _ s hs _ _ π _ _ mu _ hsq hRefl hCST P L hLc hPL
    hspecial
  exact standardLeviPacketProperFaceExpansionAt_of_special hG hi hν I hζ s hs π mu hsq
    hRefl hCST P hLc hPL hspecial

set_option maxHeartbeats 6000000 in
/-- The joint source-normalized packet conclusion holds at every relative root
rank. -/
theorem standardLeviPlancherelWavePacketAtRank :
    ∀ rank, StandardLeviPlancherelWavePacketAtRankStatement.{u,uV} (F := F) rank := by
  intro rank
  induction rank using Nat.strong_induction_on with
  | h rank ih =>
    intro S G _ _ i ν hRank hG hi hν I ζ hζ T _ s hs hindex _ _ π _ _ mu _ hsq
      hRefl hCST Ks hKs hPKs hOppKs p qrev DForward DReverse hDForward hneForward hDForwardΩ
      hDReverse hneReverse hDReverseΩ D hD hne hirr hreg K hKc hPK n _ ρ
    by_cases hzero : relativeRootRank i = 0
    · exact standardLeviPlancherelWavePacketRankZero hG hi hν I hζ s hs hindex π mu hsq
        hRefl hCST Ks hKs hPKs hOppKs p qrev hDForward hneForward hDForwardΩ
        hDReverse hneReverse hDReverseΩ hD hne hirr hreg hKc hPK ρ hzero
    · let P : DynamicInducedOrbit.DensityPackage i ζ hRefl hCST hG Aπ := {
        K := Ks
        hK := hKs
        hPK := hPKs
        hOppK := hOppKs
        p := p
        q := qrev
        DForward := DForward
        DReverse := DReverse
        hDForward := hDForward
        hneForward := hneForward
        hDForwardΩ := hDForwardΩ
        hDReverse := hDReverse
        hneReverse := hneReverse
        hDReverseΩ := hDReverseΩ
        D := D
        hD := hD
        hne := hne
        hirr := hirr
        hreg := hreg }
      apply standardLeviPlancherelWavePacketSourceNormalized_of_specialCompact_weakBounds
        hG hi hν I hζ s hs hindex π mu hsq hRefl hCST Ks hKs hPKs hOppKs p qrev
        hDForward hneForward hDForwardΩ hDReverse hneReverse hDReverseΩ hD hne hirr hreg
        hKc hPK ρ (hasSpecialPacketCompact hi ν hG hν)
      intro L hLc hPL hspecial hbasis hcover hFactors hWeyl
      exact standardLeviPacketWeakBoundsAt_of_rankIH hG hi hν I hζ s hs π mu hsq hRefl hCST
        P hLc hPL hindex ρ hspecial hbasis hcover hFactors hWeyl
        (standardLeviPacketProperFaceExpansion hG hi hν I hζ s hs π mu hsq hRefl hCST
          P L hLc hPL hspecial)
        (fun smaller hlt => ih smaller (hlt.trans_le hRank.le))

end Langlands.HarishChandraSchwartz
