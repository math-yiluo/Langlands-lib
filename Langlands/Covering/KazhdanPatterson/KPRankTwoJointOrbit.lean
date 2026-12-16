import Langlands.Covering.KazhdanPatterson.KPJointRestrictedOrbit
import Langlands.Covering.KazhdanPatterson.KPArchSignedTransfer

/-! # Regular power orbits for the joint transfer in rank two -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.MeasureTheory.Measure QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global KTheory KPArchRadial
open GeneralLinear (scalar)
open scoped Classical
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} {C : KPTraceCoverData hζ 2 c} {he : Even n}
local notation "I" => NumberField.InfinitePlace K
local notation "G" => AdelicGL K 2
local notation "H" => AdelicGL.determinantNormOne K 2
local notation "Δ" => adelicDeterminantNormOneRational K 2
local notation "R" => kpTraceNormOneEmbedding K 2
local notation "X" => RationalGL K 2
local notation "L" => fun w => GeneralLinear 2 (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "σ" => C.rationalLift
local notation "p" => kpNumberFieldAdelicProjection D
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "hr" => (by decide : (2 : ℕ) ≠ 0)

/-- The joint transfer of a spherical function at infinity with matched finite factors. -/
def kpRankTwoJointPair (T : ∀ v : I, MatchingOperator v C he)
    (a : (∀ v : I, (L) (.inr v)) → ℂ)
    (f : ∀ v : FinitePlace K, (L) (.inl v) → ℂ)
    (u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ)
    (F : H → ℂ) (U : M → ℂ) : Prop :=
  IsJointSphericalTest a ∧ (∀ v, kpTraceFiniteMatch C v (f v) (u v)) ∧
    kpJointFactoredPair D hr C.ε.val a (jointTransfer T a ∘ kpArchAssembly D) f u F U

section Comparison
variable [T2Space (AdelicGL K 2)] [LocallyCompactSpace (AdelicGL K 2)] [SecondCountableTopology (AdelicGL K 2)]
    [T2Space (AdelicGL.determinantNormOne K 2)] [LocallyCompactSpace (AdelicGL.determinantNormOne K 2)]
    [SecondCountableTopology (AdelicGL.determinantNormOne K 2)]
    [MeasurableSpace (AdelicGL.determinantNormOne K 2)] [BorelSpace (AdelicGL.determinantNormOne K 2)]
    {μ : Measure (AdelicGL.determinantNormOne K 2)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]

/-- The comparison holds on both split and elliptic regular power orbits. -/
theorem kpRankTwoJointPair.orbit {T : ∀ v : I, MatchingOperator v C he}
    {a : (∀ v : I, (L) (.inr v)) → ℂ}
    {f : ∀ v : FinitePlace K, (L) (.inl v) → ℂ}
    {u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ}
    {F : H → ℂ} {U : M → ℂ} (h : kpRankTwoJointPair T a f u F U)
    (x : X) (hx : IsRegularSemisimple (x ^ n)) :
    letI := C.topology
    letI := C.group
    ∃ hg : IsGoodCoverElement p (σ (scalar 1 * x ^ n)),
      ∀ b : TwistedGeometricMeasures Δ (MonoidHom.id _) (R x) μ,
        (∫ t, kpTraceProjectedOrbit D σ hσ hr C.levels C.proj 1 x hx hg U t ∂b.orbital) =
          ∫ t, twistedOrbitFunction (MonoidHom.id _) (R x) F t ∂b.orbital := by
  let := C.topology
  let := C.group
  have ht := kpTrace_ne_zero_of_regular_even he x hx
  obtain ⟨z,hz,hcoord,hj⟩ := kpRankTwoTraceSigns_starFamily C he x hx ht
  have hg := kpTrace_good_power C hx
  refine ⟨hg, kpJointFactoredPair.orbit D σ hσ hr C.levels C.proj
    (fun b => Subtype.ext b.property) (kpRegular_of_regular_pow hx) hx hg z hz h.2.2 ?_
    (fun v => kpTraceFiniteMatch.to_place C v (h.2.1 v) hx (hj v))⟩
  intro ν hν hi
  have ho := (jointTransfer_orbital x T h.1 hx ν hν hi).2.2.2
  refine ho.trans (congrArg (fun y => (∏ v : I, (kpTracePlaceWeyl (x ^ n) (.inr v) : ℂ)) * y) ?_)
  apply integral_congr_ae
  filter_upwards with t
  apply congrArg (jointTransfer T a)
  apply congrArg (kpArchAssembly D)
  funext v
  rw [starOrbit_out, hcoord]
  rfl

end Comparison

/-- The signed source and its transferred kernel give such a pair once their global
factorizations and finite matches have been supplied. -/
theorem KPArchRadial.SignedTransferData.jointPair {𝕜 : Type} [RCLike 𝕜]
    {P : ArchimedeanPlaceModel K 𝕜} (d : SignedTransferData P C he)
    [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
    (η : Measure (InfiniteAdelicGL K 2)) [η.IsHaarMeasure]
    [MeasurableSpace (Matrix.unitaryGroup (Fin 2) 𝕜)] [BorelSpace (Matrix.unitaryGroup (Fin 2) 𝕜)]
    (s : KPSplitPair K)
    {f : ∀ v : FinitePlace K, (L) (.inl v) → ℂ}
    {u : ∀ v : FinitePlace K, (C.datum.localCocycle (.inl v)).Extension → ℂ}
    {F : H → ℂ} {U : M → ℂ} (hf : ∀ v, kpTraceFiniteMatch C v (f v) (u v))
    (h : kpJointFactoredPair D hr C.ε.val (signedJointSource P η s)
      (d.kernel η s ∘ kpArchAssembly D) f u F U) :
    kpRankTwoJointPair d.T (signedJointSource P η s) f u F U :=
  ⟨signedJointSource_spherical P η s, hf, h⟩

end Langlands.KazhdanPatterson
