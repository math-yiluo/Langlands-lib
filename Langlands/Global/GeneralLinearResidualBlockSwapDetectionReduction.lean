import Langlands.Global.GeneralLinearResidualBlockSwapDatumPacket
import Langlands.Automorphic.GeneralLinearCuspidalDatumDetectionProof

/-! # Reduction of residual Speh data by the number of detecting blocks -/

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

variable (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]

attribute [local instance] Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearIsAffine Langlands.Automorphic.DiscreteHeckeIsolation.discreteHeckeGeneralLinearLocallyOfFiniteType
open Langlands.Automorphic Langlands.Unramified RestrictionSplitCentre
open Langlands.Automorphic.DiscreteHeckeIsolation
set_option maxRecDepth 4096
set_option maxHeartbeats 2600000
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)
open CuspidalPairPoles (IsTrivialOnSplitCentre)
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

/-- The multiset of cuspidal classes is a string of length greater than one
based at a realization trivial on the positive split centre. -/
def HasResidualSpehShape {k : ℕ} (n : Fin k → ℕ)
    (V : ∀ i, CuspidalOperatorRealization F (n i)) : Prop :=
  ∃ (m d : ℕ) (T : CuspidalOperatorRealization F d), 1 < m ∧ IsTrivialOnSplitCentre T ∧
    Finset.univ.val.map (fun i => (⟨n i, (V i).isoClass⟩ : PositiveRankCuspidalClass F)) =
      Finset.univ.val.map (fun i : Fin m =>
        (⟨d, (T.heckeDeterminantTwist (spehBlockCharacter F m i)).isoClass⟩ : PositiveRankCuspidalClass F))

section Pair

variable (r t : ℕ)
local notation "N" => (r + t + 2)
local notation "G" => groupScheme (Fin N) (CommRingCat.of F)
local notation "hGL" => isConnectedReductive_generalLinear F (Fin N)
local notation "H" => Lp ℂ 2 (canonicalMeasure F G)
local notation "M" => (r + t + 1)
local notation "D" => blockSwapRanks r t
local notation "fam" => family F N

private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono
private local instance : Fintype (relativeWeylGroup (fam).i) :=
  have := ArthurRelative.finite_relativeWeylGroup (fam).connectedReductive (fam).maximalSplit
  Fintype.ofFinite _

set_option maxHeartbeats 4500000 in
/-- A nonzero pairing in the canonical two-block datum space forces equality
of the two detecting ranks and identifies the supplied finite datum. -/
theorem speh_datum_of_twoBlockDetection
    {W : Submodule ℂ H} {U : IrreducibleOperatorSubquotient F M} {j : U.Space →ₗ[ℂ] H}
    (hj : IsCanonicalL2SummandRealization W U j)
    (hW : IsIrreducibleSubrepresentation (canonicalL2RightAction F G centralSplitTorusCharacter hGL) W)
    {k : ℕ} {n : Fin k → ℕ} {hn : ∑ i, (n i + 1) = N}
    {V : ∀ i, CuspidalOperatorRealization F (n i)}
    (R : ∀ i, CuspidalSpectralPresentation.{0,0} (V i))
    (hR : ∀ i, HasIrreducibleAdmissibleComponents (R i)) (hU : IsFiniteInducedConstituent hn R hR U)
    (S : ∀ i, CuspidalOperatorRealization F ((D) i)) (hS : ∀ i, IsTrivialOnSplitCentre (S i))
    {y v : H} (hy : y ∈ W) (hv : v ∈ cuspidalDatumPacketSpace F M D (blockSwapRanks_sum r t) S)
    (hne : ⟪v, y⟫_ℂ ≠ 0) (hc : HasBlockSwapDatumContinuation F r t (S 0) (dualRealization (S 1))) :
    r = t ∧ Finset.univ.val.map (fun i => (⟨n i, (V i).isoClass⟩ : PositiveRankCuspidalClass F)) =
      Finset.univ.val.map (fun i : Fin 2 =>
        (⟨r, ((S 0).heckeDeterminantTwist (spehBlockCharacter F 2 i)).isoClass⟩ : PositiveRankCuspidalClass F)) := by
  have hmap := map_cuspidalDatumPacketSpace_le_blockSwapPacketSpan F r t S hS hc
  refine speh_datum_of_blockSwapPacketSpan F r t (T := S 0) (T' := dualRealization (S 1)) ?_
    (hS 0) (isTrivialOnSplitCentre_dualRealization F t (hS 1)) (hGL).smoothDimension_spec hj hW R hR hU
  intro hle
  have he := Submodule.inner_right_of_mem_orthogonal (hmap ⟨v, hv, rfl⟩) (hle ⟨y, hy, rfl⟩)
  exact hne (((canonicalNormOnePullback hGL).inner_map_map v y).symm.trans he)

end Pair

variable (a : ℕ)
local notation "G" => groupScheme (Fin (a + 1)) (CommRingCat.of F)
local notation "hGL" => isConnectedReductive_generalLinear F (Fin (a + 1))
local notation "H" => Lp ℂ 2 (canonicalMeasure F G)

/-- Detection by a packet with at least three cuspidal blocks. -/
def HasHigherPacketDetection (W : Submodule ℂ H) : Prop :=
  ∃ (b : ℕ) (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1)
    (S : ∀ i, CuspidalOperatorRealization F (d i)),
    3 ≤ b ∧ (∀ i, IsTrivialOnSplitCentre (S i)) ∧
    ∃ y ∈ W, ∃ v ∈ cuspidalDatumPacketSpace F a d hd S, ⟪v, y⟫_ℂ ≠ 0

/-- The equal-rank line hypotheses for all split-trivial inducing pairs. -/
def HasEqualPairContinuation : Prop :=
  ∀ (r : ℕ) (T T' : CuspidalOperatorRealization F r), IsTrivialOnSplitCentre T →
    IsTrivialOnSplitCentre T' → HasBlockSwapDatumContinuation F r r T T'

set_option maxHeartbeats 4500000 in
/-- With the equal-rank line hypotheses, the only case left by two-block
classification is a summand detected by at least three blocks. -/
theorem speh_or_higherPacketDetection (hc : HasEqualPairContinuation F)
    {W : Submodule ℂ H} {U : IrreducibleOperatorSubquotient F a} {j : U.Space →ₗ[ℂ] H}
    (hj : IsCanonicalL2SummandRealization W U j)
    (hW : IsIrreducibleSubrepresentation (canonicalL2RightAction F G centralSplitTorusCharacter hGL) W)
    (hres : ¬ W ≤ canonicalFullAEL2CuspidalSubmodule F G centralSplitTorusCharacter parabolicDynamic hGL)
    {k : ℕ} {n : Fin k → ℕ} {hn : ∑ i, (n i + 1) = a + 1}
    {V : ∀ i, CuspidalOperatorRealization F (n i)}
    (R : ∀ i, CuspidalSpectralPresentation.{0,0} (V i))
    (hR : ∀ i, HasIrreducibleAdmissibleComponents (R i)) (hU : IsFiniteInducedConstituent hn R hR U) :
    HasResidualSpehShape F n V ∨ HasHigherPacketDetection F a W := by
  by_contra! h
  apply hres
  intro y hy
  apply generalLinearCuspidalDatumDetection F a y
  intro b d hd S hb hS v hv
  by_contra hne
  by_cases hb' : 3 ≤ b
  · exact h.2 ⟨b, d, hd, S, hb', hS, y, hy, v, hv, hne⟩
  have hb2 : b = 2 := by omega
  subst b
  obtain ⟨r, t, rfl⟩ : ∃ r t, d = blockSwapRanks r t := by
    refine ⟨d 0, d 1, ?_⟩
    funext i
    fin_cases i <;> rfl
  have ha : a = r + t + 1 := Nat.succ.inj (hd.symm.trans (blockSwapRanks_sum r t))
  subst a
  have hpair : HasBlockSwapDatumContinuation F r t (S 0) (dualRealization (S 1)) := by
    intro he
    subst t
    exact hc r (S 0) (dualRealization (S 1)) (hS 0)
      (isTrivialOnSplitCentre_dualRealization F r (hS 1)) rfl
  have he := speh_datum_of_twoBlockDetection F r t hj hW R hR hU S hS hy hv hne hpair
  exact h.1 ⟨2, r, S 0, by decide, hS 0, he.2⟩

/-- The full residual Speh datum conclusion follows from equal-rank continuation
and the classification of summands detected by at least three blocks. -/
theorem residualSpehDatum_of_higherPacketDetection
    (hc : ∀ (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)],
      HasEqualPairContinuation F)
    (hh : ∀ (F : Type) [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] (a : ℕ)
      (W : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F (groupScheme (Fin (a + 1)) (CommRingCat.of F))))) (U : IrreducibleOperatorSubquotient F a) (j : U.Space →ₗ[ℂ] (Lp ℂ 2 (canonicalMeasure F (groupScheme (Fin (a + 1)) (CommRingCat.of F))))),
      IsCanonicalL2SummandRealization W U j →
      IsIrreducibleSubrepresentation (canonicalL2RightAction F (groupScheme (Fin (a + 1)) (CommRingCat.of F)) centralSplitTorusCharacter (isConnectedReductive_generalLinear F (Fin (a + 1)))) W →
      (¬ W ≤ canonicalFullAEL2CuspidalSubmodule F (groupScheme (Fin (a + 1)) (CommRingCat.of F)) centralSplitTorusCharacter parabolicDynamic (isConnectedReductive_generalLinear F (Fin (a + 1)))) →
      HasHigherPacketDetection F a W →
      ∀ (k : ℕ) (n : Fin k → ℕ) (hn : ∑ i, (n i + 1) = a + 1)
        (V : ∀ i, CuspidalOperatorRealization F (n i))
        (R : ∀ i, CuspidalSpectralPresentation.{0,0} (V i))
        (hR : ∀ i, HasIrreducibleAdmissibleComponents (R i)),
        IsFiniteInducedConstituent hn R hR U → HasResidualSpehShape F n V) :
    GeneralLinearResidualSpehDatumStatement := by
  intro F _ _ _ a W hW hres U j hj k n hn V R hR hU
  exact (speh_or_higherPacketDetection F a (hc F) hj hW hres R hR hU).elim id
    fun he => hh F a W U j hj hW hres he k n hn V R hR hU

end Langlands.Global.GeneralLinearResidual
