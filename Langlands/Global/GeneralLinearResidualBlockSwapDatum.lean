import Langlands.Global.GeneralLinearResidualBlockSwapLineSpectrum
import Langlands.Automorphic.GeneralLinearConstituentHeckeScalars
import Langlands.Automorphic.GeneralLinearResidualSpehCuspidalSupportReductionProof
import Langlands.Global.GlobalPlaceTopologyFacts

/-! # Exact cuspidal data from a nonzero two-block packet pairing -/

noncomputable section
open MeasureTheory
open scoped NNReal
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct ComplexConjugate InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry
open GeneralLinearStandardFamily (family blockIndex isIwasawaCompact_p isIwasawaCompact_p_blockIndex
  relativeBlockParameter)
variable (F : Type) [Field F] [NumberField F] (r t : ℕ)

local notation "N" => (r + t + 2)
local notation "B" => blockShape r t
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin N) 𝕜
local notation "A" => AdelicGroupPoints F G
local notation "fam" => family F N
local notation "I" => blockIndex F N B

attribute [local instance] Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearIsAffine Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearLocallyOfFiniteType
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin N) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin N) 𝕜
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono

open Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
open CompletionPadic (padicField)
open Correspondence (sphericalSubgroup)
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)
open CuspidalPairPoles (IsTrivialOnSplitCentre)
local notation "hGL" => isConnectedReductive_generalLinear F (Fin N)
local notation "H" => Lp ℂ 2 (canonicalMeasure F G)
local notation "M" => (r + t + 1)

variable [CompactSpace (AdeleQuotient F)]

/-- A nonzero packet pairing on the centred two-block line together with
the geometric and continuation hypotheses for contour detection. -/
def HasBlockSwapPacketPairing (T : CuspidalOperatorRealization F r)
    (T' : CuspidalOperatorRealization F t) (x : H) : Prop :=
  ∃ (φ : AdelicGL F N → ℂ) (f : smoothHeightProfiles),
    IsSection T T' φ ∧
    (fam).IsCuspidalAlong I (blockSwapSchemeSection F r t φ) ∧
    IsSplitComponentEquivariant ((fam).p I) ((fam).l I) (blockSwapSchemeSection F r t φ) ∧
    (r = t → ∃ s : ℝ, HasBlockSwapIntertwiningLinePoleProfile F r t φ s (IsBlockSwapSelfPair T T')) ∧
    (r = t → ∀ g : A, HasRightQuotientContinuation (fun z => blockSwapStandardIntegral F r t
      (blockSwapSchemeSection F r t φ) (z • lineParameter F r t) g)) ∧
    blockSwapProfilePairing F r t (blockSwapSchemeSection F r t φ) (canonicalNormOnePullback hGL x) f ≠ 0


theorem HasBlockSwapPacketPairing.eventually_spectrum
    [Fintype (relativeWeylGroup (fam).i)]
    {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
    {x : H} (hx : HasBlockSwapPacketPairing F r t T T' x)
    (hT : IsTrivialOnSplitCentre T) (hT' : IsTrivialOnSplitCentre T')
    {d : ℕ} (hs : SmoothOfRelativeDimension d (G).X.hom)
    (P : CuspidalSpectralPresentation.{0,0} T) (Q : CuspidalSpectralPresentation.{0,0} (dualRealization T'))
    (hI : HasIrreducibleAdmissibleComponents P) (hI' : HasIrreducibleAdmissibleComponents Q) :
    ∀ᶠ v in Filter.cofinite, ∀ (hP : v ∉ P.exceptional) (hQ : v ∉ Q.exceptional)
      (α : Eigenvalues N), HasStandardHeckeScalars v x α →
        r = t ∧ Finset.univ.val.map (blockSwapLineClass T T' 1) =
          Finset.univ.val.map (fun i : Fin 2 =>
            (⟨r, (T.heckeDeterminantTwist (spehBlockCharacter F 2 i)).isoClass⟩ : PositiveRankCuspidalClass F)) ∧
        twoBlockLineEigenvalues r t (blockSwapLocalSpectrumTuple r t
          (P.spectralSystem.eigenvalues v hP) (Q.spectralSystem.eigenvalues v hQ))
          (blockSwapLocalCardinality v) 1 = α := by
  obtain ⟨φ, f, hφ, hc, hsp, hp, hcont, hne⟩ := hx
  obtain ⟨S, hS⟩ := hφ.exists_isSphericalSectionOutside
  filter_upwards [S.eventually_cofinite_notMem] with v hv
  intro hP hQ α hα
  obtain ⟨y, rfl, hy⟩ := hα
  have hsec := hasBlockSwapLocalSections_of_spherical F r t v hφ hS hv P Q
    (hI v).1 (hI v).2 hP (hI' v).1 (hI' v).2 hQ
  have hpair := HasBlockSwapLocalSections.heckePair F r t v hsec hsp α y hy
  have hq : 1 < blockSwapLocalCardinality v := by
    change (1 : ℝ) < (CuspidalPairFunctionalEquation.residueCardinality v : ℝ)
    exact_mod_cast (show 1 < CuspidalPairFunctionalEquation.residueCardinality v from
      CuspidalPairEulerConvergence.two_le_residueCardinality v)
  have he := equal_ranks_and_speh_of_blockSwapHeckePair F r t (T := T) (T' := T') (φ := φ) (f := f)
    (cuspidalSplitCentreUnitaryCentralCharacter F r T hT)
    (cuspidalSplitCentreUnitaryCentralCharacter F t T' hT') hφ hs hc hsp hp hcont _ hq
    (padicField v) α _ hpair hne
  exact ⟨he.1, he.2.1, he.2.2.1⟩

private local instance (n : ℕ) : AddCommGroup (RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (AutomorphicForms F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (StableAutomorphicFunctions F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) (S : OperatorRealization F n) : AddCommGroup S.Space :=
  Submodule.addCommGroup _

set_option maxHeartbeats 4500000 in
/-- A packet pairing with one vector of a realized irreducible summand
forces every supplied finite cuspidal datum to be the indicated Speh pair. -/
theorem HasBlockSwapPacketPairing.speh_datum
    [Fintype (relativeWeylGroup (fam).i)]
    {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
    {W : Submodule ℂ H} {U : IrreducibleOperatorSubquotient F M} {j : U.Space →ₗ[ℂ] H}
    {x : U.Space} (hx : HasBlockSwapPacketPairing F r t T T' (j x))
    (hT : IsTrivialOnSplitCentre T) (hT' : IsTrivialOnSplitCentre T')
    {d : ℕ} (hs : SmoothOfRelativeDimension d (G).X.hom)
    (hj : IsCanonicalL2SummandRealization W U j)
    (hW : IsIrreducibleSubrepresentation (canonicalL2RightAction F G centralSplitTorusCharacter hGL) W)
    {k : ℕ} {n : Fin k → ℕ} {hn : ∑ i, (n i + 1) = N}
    {V : ∀ i, CuspidalOperatorRealization F (n i)}
    (R : ∀ i, CuspidalSpectralPresentation.{0,0} (V i))
    (hR : ∀ i, HasIrreducibleAdmissibleComponents (R i)) (hU : IsFiniteInducedConstituent hn R hR U) :
    r = t ∧ Finset.univ.val.map (fun i => (⟨n i, (V i).isoClass⟩ : PositiveRankCuspidalClass F)) =
      Finset.univ.val.map (fun i : Fin 2 =>
        (⟨r, (T.heckeDeterminantTwist (spehBlockCharacter F 2 i)).isoClass⟩ : PositiveRankCuspidalClass F)) := by
  obtain ⟨P, hP⟩ := exists_presentation_hasIrreducibleAdmissibleComponents.{0} T
  obtain ⟨Q, hQ⟩ := exists_presentation_hasIrreducibleAdmissibleComponents.{0} (dualRealization T')
  have he := HasBlockSwapPacketPairing.eventually_spectrum F r t hx hT hT' hs P Q hP hQ
  have ha := hj.eventually_hasStandardHeckeScalars hW R hR hU x
  let : Infinite (Langlands.Global.FinitePlace F) := numberField_finitePlaces_infinite F
  obtain ⟨v, h₁, h₂, hvP, hvQ, hvR⟩ := (he.and (ha.and (P.exceptional.eventually_cofinite_notMem.and
    (Q.exceptional.eventually_cofinite_notMem.and
      (SpectralSystem.finiteSum (fun i => (R i).spectralSystem)).exceptional.eventually_cofinite_notMem)))).exists
  obtain ⟨α, _, hα⟩ := h₂ hvR
  obtain ⟨hrt, heq, _⟩ := h₁ hvP hvQ α hα
  refine ⟨hrt, Eq.trans (classes_eq_blockSwapLineClass_of_eventually P Q 1 R ?_) heq⟩
  filter_upwards [he, ha] with w hw hw'
  intro hp hq hr
  obtain ⟨β, hβ, hb⟩ := hw' hr
  exact (congrArg Subtype.val (hw hp hq β hb).2.2).trans hβ

end Langlands.Global.GeneralLinearResidual
