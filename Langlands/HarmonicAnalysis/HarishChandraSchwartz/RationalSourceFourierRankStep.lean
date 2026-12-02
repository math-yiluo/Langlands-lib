import Langlands.Global.AdelicRestrictionSplitCentreCanonical
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalProjectedLevelOrbitFiniteness
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceProperFourierKernelProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSplitCenterHeightProof

/-! # Fourier injectivity from the smaller ranks and finite projected levels -/

noncomputable section

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj NNReal
open Langlands.Aubert.General Langlands.BruhatTits.SpecialCompact
open Langlands.GroupScheme Langlands.Haar Langlands.Plancherel
open Langlands.AlgebraicGeometry.PointTopology Langlands.QuotientIntegration

namespace Langlands.HarishChandraSchwartz

open RationalSemistandard RationalSemistandard.FourierInversion

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {ν : cocharacterLattice S} {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  {Z : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  (a : ∀ r, (Z r).toGrp ⟶ (chosenLeviModel r).scheme) (ha : ∀ r, IsSplitComponent (a r))
  [∀ r, ((chosenLeviModel r).splitCenter (a r)).Normal]
  [∀ r, MeasurableSpace (levi r ⧸ (chosenLeviModel r).splitCenter (a r))]
  [∀ r, BorelSpace (levi r ⧸ (chosenLeviModel r).splitCenter (a r))]
  (μR : ∀ r, Measure (levi r ⧸ (chosenLeviModel r).splitCenter (a r)))
  [∀ r, (μR r).IsHaarMeasure] [∀ r, (μR r).IsInvInvariant]
  (d : ∀ r : SemistandardSpectralIndex i, CompactData r)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
/-- Advance the zero case of Fourier inversion at the source compact using
strictly lower rank injectivity and the finite projected cuspidal levels
of this group. -/
theorem sourceFourierInjectivity_of_finiteProjectedLevels
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
    (hν : IsGenericCocharacter i ν) (hρ : IsClosedSubgroup ρ)
    (hVertex : WeakExpansion.IsSpecialVertexCompact ν hi K)
    (hd : ∀ r, (d r).compact = K)
    (hμ : ∀ r, μR r = (chosenLeviModel r).sourceQuotientHaar (a r) K hK)
    (hLower : RationalStrictlyLowerRankSourceFourierInjectivityStatement.{u, uV} (relativeRootRank i))
    (hsw : SquareIntegrableWeight (RationalDynamicSource.ambientHaar K hK)
      (rationalXi hK hPK) (rationalHeight (F := F) ρ))
    (hT : ∀ (r : SemistandardSpectralIndex i)
      (A : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi r)),
      IsSquareIntegrableModCentralSubgroup ((chosenLeviModel r).splitCenter (a r))
        ((chosenLeviModel r).splitCenter_le_center (a r) (ha r)) A.obj.representation (μR r) →
        HasTemperedCoefficients (rationalXi hK hPK) (rationalHeight (F := F) ρ)
          ((normalizedInductionFunctor (decomposition r) (isClosed_radical r)).obj A.obj).representation)
    (hfinite : RationalCuspidalProjectedLevelsFiniteAt hK hPK ρ) :
    letI := sourceAmbientHaar_isMulRightInvariant hG hK
    FourierInjectivityStatement hG hi hν hK hPK ρ hsw a ha μR d
      (rationalSemistandardModularNormalization hG hi) hT := by
  let := sourceAmbientHaar_isMulRightInvariant hG hK
  intro f hf
  let hδ := rationalSemistandardModularNormalization hG hi
  have hfProper : rationalSemistandardProperFourier hG hi hν hK hPK ρ hsw a ha μR d hδ hT f = 0 := by
    apply (rationalSemistandardProperFourier_eq_zero_iff hG hi hν hK hPK ρ hsw a ha μR d hδ hT f).mpr
    intro t _
    rw [hf]
    rfl
  have hfCusp := (sourceProperFourierKernel hK hPK ρ a ha μR d hG hi hν hsw hT
    hρ hVertex hd hμ hLower f).mp hfProper
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  obtain ⟨T, s, hs⟩ := exists_isSplitComponent G
  let A := (rationalPoints.map s).range
  have hA : A ≤ Subgroup.center (rationalPoints G) := hs.isCentralSplitTorus.isCentral.range_le_center
  have hAc : IsClosed (A : Set (rationalPoints G)) := isClosed_range_splitComponent G s hs
  let : A.Normal := A.normal_of_le_center hA
  let : LocallyCompactSpace A := hAc.locallyCompactSpace
  let : SecondCountableTopology A := inferInstanceAs
    (SecondCountableTopology (A : Set (rationalPoints G)))
  let : BorelSpace A := Subtype.borelSpace _
  let : IsClosed (A : Set (rationalPoints G)) := hAc
  let : MeasurableSpace (rationalPoints G ⧸ A) := borel _
  let : BorelSpace (rationalPoints G ⧸ A) := ⟨rfl⟩
  let μG := RationalDynamicSource.ambientHaar K hK
  let μA : Measure A := Measure.haar
  let μQ : Measure (rationalPoints G ⧸ A) := Measure.haar
  have hcentral := RationalSplitCenterHeightStatement.centralWeights K.isOpen hK hPK ρ
    rationalSplitCenterHeight hG hs hρ μA
  let : Fintype (RationalPointFamily.SimpleRoot i ν) :=
    (hi.isSplitSubtorus.1.finite_simpleRelativeRoots i ν).fintype
  let p := standardIndex hG hi hν Finset.univ
  have hP : parabolic p = ⊤ := RationalPointFamily.parabolic_univ_eq_top i ν standardCocharacter hG hi hν
  have hM : levi p = ⊤ := RationalPointFamily.levi_univ_eq_top i ν standardCocharacter hG hi hν
  have hU : radical p = ⊥ := RationalPointFamily.unipotent_univ_eq_bot i ν
  have hmap := fullLeviSplitCenter_map hG hi hν (chosenLeviModel p) (a p) s (ha p) hs hM
  refine rationalCuspidalDiscreteActionSeparationOfWeights.{u, uV} F G hG S i hi ν hν K hK hPK N ρ
    T s hs μA μG μQ hcentral (rationalL2Weights K.isOpen hK hPK ρ hsw)
    (hfinite T s hs μA) f hfCusp ?_
  let C := (chosenLeviModel p).splitCenter (a p)
  let hC := (chosenLeviModel p).splitCenter_le_center (a p) (ha p)
  apply rationalFullLeviFourierActionVanishing hG hi hν hK hPK ρ hsw p (d p) (hδ p)
    A hA μQ C hC (μR p) (hT p) hP hM hU hmap f
  intro B hB
  let O : OrbitClass (chosenLeviModel p) (a p) (ha p) (μR p) :=
    Quotient.mk _ (discreteSeriesClass C hC (μR p) B hB)
  let B' := orbitRepresentativeMember (chosenLeviModel p) (a p) (ha p) (μR p) O B hB rfl
  let t : RationalSemistandardTheta.{u, uV} a ha μR := ⟨p, O⟩
  exact congrArg (fun w : RationalSemistandardThetaSections.{u, uV} a ha μR => w t B') hf

end Langlands.HarishChandraSchwartz
