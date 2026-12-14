import Langlands.Global.GeneralLinearResidualBlockSwapDatum
import Langlands.Global.AdelicBlockScalarModulus
import Langlands.Global.LocalWavePacketParabolicIsoTransport

/-! # Detection by the closed span of two-block packets -/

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

open CuspidalPairPoles (isPositiveArchimedeanScalar_positiveRealIdeles)

/-- Split-centre invariance passes to the chosen contragredient realization. -/
theorem isTrivialOnSplitCentre_dualRealization {T : CuspidalOperatorRealization F r}
    (hT : IsTrivialOnSplitCentre T) : IsTrivialOnSplitCentre (dualRealization T) := by
  have hc := NormPowerTwist.isTrivialOnSplitCentre_conjugate hT
  obtain ⟨ω, _, hω⟩ := cuspidalSplitCentreUnitaryCentralCharacter F r T.conjugate hc
  have hd : (dualRealization T).realization.IsContragredientOf T.realization :=
    (cuspidalContragredientExistence F r T).choose_spec
  obtain ⟨e⟩ := (RankinSelbergGlobal.SelfPair.conjugate_isContragredientOf T
    (cuspidalSplitCentreUnitaryCentralCharacter F r T hT)).nonempty_equivalence hd
  obtain ⟨f, x, hx⟩ := T.conjugate.realization.exists_evaluate_ne_zero T.conjugate.irreducible
  intro a ha v y
  have h := T.conjugate.realization.centralCharacter_evaluate ω hω f a x
  rw [hc a ha f x] at h
  have hωa : (centralIdeleCharacter F ω a : ℂ) = 1 :=
    mul_right_cancel₀ hx (h.symm.trans (one_mul _).symm)
  rw [(dualRealization T).realization.centralCharacter_evaluate ω (e.hasCentralCharacter hω),
    hωa, one_mul]

section Split
attribute [local instance] squareTwistParabolicAffine squareTwistParabolicFiniteType
  squareTwistLeviAffine squareTwistLeviFiniteType
open AdelicBlockParabolic
open GeneralLinearStandardFamily (parabolicIso parabolicIso_hom_comp leviIso leviIso_hom_comp)
local notation "q" => blockParabolicHom (Fin N) 𝕜 (blockShapeWeight B)
local notation "l" => blockLeviInclusion F B
omit [NumberField F] in
private theorem packet_levi_eq : (leviIso F B).hom ≫ l = (fam).l I ≫ (parabolicIso F B).hom := by
  let e := q
  let : Mono e.hom.hom := Over.mono_of_mono_left _
  let : Mono e := (Grp.forget _).mono_of_mono_map (f := e) (by change Mono e.hom.hom; infer_instance)
  apply (cancel_mono e).mp
  simp only [e, Category.assoc, parabolicIso_hom_comp, leviIso_hom_comp]

/-- For split-trivial inducing data the section transforms by the half modulus. -/
theorem splitEquivariant_blockSwapSchemeSection
    {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
    (hT : IsTrivialOnSplitCentre T) (hT' : IsTrivialOnSplitCentre T')
    {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ) :
    IsSplitComponentEquivariant ((fam).p I) ((fam).l I) (blockSwapSchemeSection F r t φ) := by
  have hd := isTrivialOnSplitCentre_dualRealization F t hT'
  let R := blockRealizations T T'
  have hfixed (i : Fin 2) (z : ℝ≥0ˣ) (v : (R i).Space) (x : AdelicGL F ((B).size i)) :
      ContinuousRationalFunctions.evaluate F ((B).size i) ((R i).toContinuous v)
        (AdelicGL.scalar F ((B).size i) (PositiveRealIdeles.full F z) * x) =
        ContinuousRationalFunctions.evaluate F ((B).size i) ((R i).toContinuous v) x := by
    fin_cases i
    · exact hT _ (isPositiveArchimedeanScalar_positiveRealIdeles z) v x
    · exact hd _ (isPositiveArchimedeanScalar_positiveRealIdeles z) v x
  have he : IsSplitComponentEquivariant q l (blockSwapSchemeSection F r t φ) :=
    AdelicBlockScalarModulus.splitEquivariant_of_fixedBlockScalars R hfixed (realizedSection hφ)
  intro a ha g
  rw [map_levi_iso (parabolicIso F B) (parabolicIso_hom_comp F B) (leviIso F B) (packet_levi_eq F r t),
    he _ (RestrictionSplitCentre.map_mem_canonicalSubgroup (leviIso F B) ha),
    ← parameterRestrict_halfModulusParameter_iso (parabolicIso F B),
    parameterPower_levi_iso (parabolicIso F B) (leviIso F B) (packet_levi_eq F r t)]

end Split


private theorem exists_pairing_of_dense_range {X Y Z : Type} [AddCommGroup X] [Module ℂ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
    {j : X →ₗ[ℂ] Y} {W : Submodule ℂ Y} (hj : (LinearMap.range j).topologicalClosure = W)
    {i : Y →ₗᵢ[ℂ] Z} {s : Set Z}
    (hne : ¬ W.map i.toLinearMap ≤ (Submodule.span ℂ s).topologicalClosureᗮ) :
    ∃ x : X, ∃ z ∈ s, ⟪i (j x), z⟫_ℂ ≠ 0 := by
  by_contra! h
  apply hne
  rintro _ ⟨y, hy, rfl⟩
  rw [Submodule.orthogonal_closure]
  apply (Submodule.mem_orthogonal' _ _).mpr
  intro z hz
  rw [← hj] at hy
  refine closure_minimal (s := (LinearMap.range j : Set Y))
    (t := {y | ⟪i y, z⟫_ℂ = 0}) ?_ (isClosed_eq (by fun_prop) continuous_const) hy
  rintro _ ⟨x, rfl⟩
  have hs : Submodule.span ℂ s ≤ (ℂ ∙ i (j x))ᗮ :=
    Submodule.span_le.mpr fun w hw => Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (h x w hw)
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hs hz)

local notation "dG" => normOneRationalQuotientHaarMeasure F G
local notation "Q₁" => NormOneRationalQuotient F G

/-- Incomplete Eisenstein series from the fixed pair of
cuspidal realizations, with the line hypotheses imposed in equal ranks. -/
def blockSwapPackets (T : CuspidalOperatorRealization F r)
    (T' : CuspidalOperatorRealization F t) : Set (Lp ℂ 2 dG) :=
  {z | ∃ (φ : AdelicGL F N → ℂ) (f : smoothHeightProfiles),
    IsSection T T' φ ∧
    (fam).IsCuspidalAlong I (blockSwapSchemeSection F r t φ) ∧
    (r = t → ∃ s : ℝ, HasBlockSwapIntertwiningLinePoleProfile F r t φ s (IsBlockSwapSelfPair T T')) ∧
    (r = t → ∀ g : A, HasRightQuotientContinuation (fun z => blockSwapStandardIntegral F r t
      (blockSwapSchemeSection F r t φ) (z • lineParameter F r t) g)) ∧
    (z : Lp ℂ 2 dG) =ᵐ[dG] fun q : Q₁ =>
      blockSwapProfilePeriodization F r t (blockSwapSchemeSection F r t φ) f q.out.val}

/-- The closed complex span of the two-block packets in the norm-one quotient. -/
def blockSwapPacketSpan (T : CuspidalOperatorRealization F r)
    (T' : CuspidalOperatorRealization F t) : Submodule ℂ (Lp ℂ 2 dG) :=
  (Submodule.span ℂ (blockSwapPackets F r t T T')).topologicalClosure

set_option maxHeartbeats 4500000 in
/-- Detection on the closed packet span gives a nonzero profile pairing on the
algebraic subquotient of the summand. -/
theorem exists_blockSwapPacketPairing_of_span
    {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
    {W : Submodule ℂ H} {U : IrreducibleOperatorSubquotient F M} {j : U.Space →ₗ[ℂ] H}
    (hT : IsTrivialOnSplitCentre T) (hT' : IsTrivialOnSplitCentre T')
    (hj : IsCanonicalL2SummandRealization W U j)
    (hne : ¬ W.map (canonicalNormOnePullback hGL).toLinearMap ≤ (blockSwapPacketSpan F r t T T')ᗮ) :
    ∃ x : U.Space, HasBlockSwapPacketPairing F r t T T' (j x) := by
  have hex := exists_pairing_of_dense_range (j := j) (W := W) hj.2.2.2.1
    (i := canonicalNormOnePullback hGL) (s := blockSwapPackets F r t T T') hne
  obtain ⟨x, z, ⟨φ, f, hφ, hc, hp, hcont, hz⟩, hx⟩ := hex
  refine ⟨x, φ, f, hφ, hc, splitEquivariant_blockSwapSchemeSection F r t hT hT' hφ,
    hp, hcont, ?_⟩
  intro he
  apply hx
  rw [← he]
  symm
  rw [blockSwapProfilePairing, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hz] with q hq
  exact congrArg (fun w : ℂ => ⟪(canonicalNormOnePullback hGL (j x)) q, w⟫_ℂ) hq.symm

/-- Any realized irreducible summand detected by the closed two-block packet
span has the exact pair of Speh twists as its finite cuspidal datum. -/
theorem speh_datum_of_blockSwapPacketSpan
    [Fintype (relativeWeylGroup (fam).i)]
    {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
    {W : Submodule ℂ H} {U : IrreducibleOperatorSubquotient F M} {j : U.Space →ₗ[ℂ] H}
    (hne : ¬ W.map (canonicalNormOnePullback hGL).toLinearMap ≤ (blockSwapPacketSpan F r t T T')ᗮ)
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
  obtain ⟨x, hx⟩ := exists_blockSwapPacketPairing_of_span F r t hT hT' hj hne
  exact HasBlockSwapPacketPairing.speh_datum F r t hx hT hT' hs hj hW R hR hU

end Langlands.Global.GeneralLinearResidual
