import Langlands.Covering.KazhdanPatterson.KPTraceCuspidalCharacter
import Langlands.Covering.KazhdanPatterson.KPTraceRealizedIsolation
import Langlands.Covering.KazhdanPatterson.KPLinearFactorTransport
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSplitAction

/-! # Linear compression traces with normalized split and central integrals -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Automorphic Langlands.TraceFormula
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis
open DiscreteHeckeIsolation GeneralLinearLocalChart ArchimedeanGL GroupSchemeFunctions
open Langlands.Correspondence CompletionPadic

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
private local instance (p : Global.FinitePlace K) : TotallyDisconnectedSpace (PlaceGroupPoints K
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr p)) :=
  GeneralLinearLocalChart.totallyDisconnectedSpace K r p

open OperatorDeterminantSlice
attribute [local instance] kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

set_option hygiene false in
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)

attribute [local instance] kpLinearFactorsCuspidalComplete
open NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity Classical
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
open GeneralLinearGroupPoints PositiveRealTorus kpTraceCentreCoordinates
open scoped NNReal
local notation "hGL" => isConnectedReductive_generalLinear K (Fin (r + 1))
local notation "H" => Lp ℂ 2 (canonicalMeasure K GLG)
local notation "A" => AdelicGroupPoints K GLG
set_option hygiene false in
local notation "N" => AdelicGL.determinantNormOne K (r+1)
local notation "e" => adelicHomeomorph K (r+1)
local notation "d" => ContinuousMulEquiv.symm (kpTraceNormSplit (K := K) (Nat.succ_ne_zero r))
set_option hygiene false in
local notation "δ" => Measure.map (normOneAdelicHomeomorph K (r+1))
  (Measure.haar : Measure (normOneSubgroup K GLG))
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
variable [T2Space N] [LocallyCompactSpace N] [SecondCountableTopology N]
  [MeasurableSpace N] [BorelSpace N] [(δ).IsHaarMeasure]
  (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] (c : ℂ)
  {Γ : Subgroup N} (t : KPTraceCentralTest Γ)

/-- Conversion from the central cutoff action to the normalized product of
finite characters and the infinite trace on a linear cuspidal summand. -/
def kpTraceLinearCompressionScale : ℂ :=
  kpSplitActionScale ((e).trans d) α (δ) t (Measure.haar : Measure A) c *
    (kpLinearNormalization K r)⁻¹

theorem kpTraceLinearCompressionScale_ne_zero [DiscreteTopology (Γ.subgroupOf (Subgroup.center N))]
    [t.μ.IsHaarMeasure] (hc : c ≠ 0) : kpTraceLinearCompressionScale α c t ≠ 0 := by
  exact mul_ne_zero (kpSplitActionScale_ne_zero ((e).trans d) α (δ) t Measure.haar hc)
    (inv_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr (kpLinearFactors_commonScale K r).choose_spec.1.ne')))

omit [T2Space N] in
theorem kpTraceLinearCompressionScale_congr [DiscreteTopology (Γ.subgroupOf (Subgroup.center N))]
    (t' : KPTraceCentralTest Γ) (hm : t.μ = t'.μ) :
    kpTraceLinearCompressionScale α c t = kpTraceLinearCompressionScale α c t' := by
  unfold kpTraceLinearCompressionScale
  rw [kpSplitActionScale_congr _ _ _ _ _ _ _ hm]

set_option hygiene false in
local notation "L" => fun p : Global.FinitePlace K => (HeightOneSpectrum.adicAbv K p).Completion
local notation "M" => fun p : Global.FinitePlace K => GeneralLinear (r + 1) (L p)

private local instance (p : Global.FinitePlace K) : MeasurableSpace (M p) := borel _
private local instance (p : Global.FinitePlace K) : BorelSpace (M p) := ⟨rfl⟩
private local instance (p : Global.FinitePlace K) : T2Space (M p) := LocalFieldTopology.generalLinear_t2Space _ _
private local instance (p : Global.FinitePlace K) : LocallyCompactSpace (M p) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace _ _
private local instance (p : Global.FinitePlace K) : TotallyDisconnectedSpace (M p) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace _ _

variable (u : ∀ p : Global.FinitePlace K, FiniteCompletion K p ≃+* (HeightOneSpectrum.adicAbv K p).Completion)
  (hu : ∀ p, Continuous (u p) ∧ Continuous (u p).symm) (V : Finset (Global.FinitePlace K))

private local instance (p : Global.FinitePlace K) : (kpLinearCompletionHaar u hu r p).IsHaarMeasure :=
  (kpLinearCompletionChart p (u p) (hu p).1 (hu p).2 r).isHaarMeasure_map (localHaar K r p)

/-- Product formula for a cut linear operator. The test in full adelic
coordinates may carry a common scalar `a` from the local normalizations. -/
theorem kpTraceLinearOperator.compression (S : KPLinearIndex K r)
    {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} (hχ : S.val.HasCentralCharacter χ)
    (hω : t.ω = kpTraceCuspidalCharacter r χ)
    {P : H →L[ℂ] H} (hP : kpTraceLinearOperator t.cut P)
    {k : AdelicGL K (r+1) → ℂ} (ht : t.f = kpTraceNormalizedSplit d α c k)
    {v : Global.FinitePlace K} (hv : kpTraceLinearSlices v (k ∘ (e)))
    (hk : IsAdelicTestFunction K GLG (k ∘ (e)))
    (g : SmoothCompactKernel K (r + 1)) (f : ∀ p : V, SchwartzBruhat (M p.val)) (a : ℂ)
    (he : k ∘ (e) = a • kpLinearRestrictedTest V g (kpLinearCompletionTests u hu V f))
    {s : Langlands.Unramified.SpectralSystem (Global.FinitePlace K) (r + 1)}
    (hs : CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{0, 0} S.val.isoClass s)
    (hV : s.exceptional ⊆ V) (W : V → Type) [∀ p, AddCommGroup (W p)] [∀ p, Module ℂ (W p)]
    (π : ∀ p : V, Representation ℂ (M p.val) (W p)) (hπ : ∀ p, IsAdmissible (π p))
    (hi : ∀ p, (π p).IsIrreducible)
    (h : ∀ p, IsCuspidalRealizationLocalComponent S.val p.val
      ((π p).comp (Matrix.GeneralLinearGroup.map (u p.val).toRingHom))) :
    KPTraceCoverData.linearClassWeight P (kpLinearClass S) =
      (kpTraceLinearCompressionScale α c t * a) *
      ((∏ p : V, Character.distribution (kpLinearCompletionHaar u hu r p.val)
        (π p) (hπ p) (f p)) * operatorTrace (kpLinearInfiniteOperator S g)) := by
  let F := kpLinearCompletionTests u hu V f
  have heq : canonicalIntegratedAction K GLG hGL (k ∘ (e))
      (hk.1.1.integrable_of_hasCompactSupport hk.2.1) = a • kpLinearRestrictedAction V g F := by
    ext1 x
    rw [_root_.smul_apply]
    let R := canonicalL2RightAction K GLG centralSplitTorusCharacter hGL
    change (∫ y, (k ∘ (e)) y • R y x ∂Measure.haar) =
      a • ∫ y, kpLinearRestrictedTest V g F y • R y x ∂Measure.haar
    rw [he, ← integral_smul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => (mul_smul a _ _))
  have hU := hv.splitOperator α c hk
  rw [heq, smul_smul, ← ht] at hU
  have hq := kpLinearRestrictedWeight_completion S u hu V g f (fun _ => 0) 0 hs hV W π hπ hi h
  simp only [kpLinearRestrictedWeight, kpLinearTraceWeight_apply, ite_true] at hq
  have hne : kpLinearNormalization K r ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (kpLinearFactors_commonScale K r).choose_spec.1.ne')
  rw [KPTraceCoverData.linearClassWeight_apply, kpTraceLinearOperator.cut_trace t S hχ hω hP hU,
    ← hq, kpTraceLinearCompressionScale, kpSplitActionScale, t.cutScalar_self, kpTraceLinearSplitScale]
  field_simp
  rfl

end Langlands.KazhdanPatterson
