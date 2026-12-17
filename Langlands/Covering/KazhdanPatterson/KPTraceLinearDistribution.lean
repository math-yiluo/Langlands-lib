import Langlands.Covering.KazhdanPatterson.KPTraceLinearCoordinates
import Langlands.Covering.KazhdanPatterson.KPTraceScaledUnitMatch
import Langlands.BaseChange.TraceDistributionHaarScaling

/-! # Ordinary compression with the prescribed finite Haar measures -/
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

set_option hygiene false in
local notation "L" => fun p : Global.FinitePlace K => (HeightOneSpectrum.adicAbv K p).Completion
set_option hygiene false in
local notation "M" => fun p : Global.FinitePlace K => GeneralLinear (r + 1) (L p)

private local instance (p : Global.FinitePlace K) : MeasurableSpace (M p) := borel _
private local instance (p : Global.FinitePlace K) : BorelSpace (M p) := ⟨rfl⟩
private local instance (p : Global.FinitePlace K) : T2Space (M p) := LocalFieldTopology.generalLinear_t2Space _ _
private local instance (p : Global.FinitePlace K) : LocallyCompactSpace (M p) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace _ _
private local instance (p : Global.FinitePlace K) : TotallyDisconnectedSpace (M p) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace _ _

open Filter Langlands.ClassFieldTheory.Global.Artin
local notation "u" => kpTraceCompletion (K := K)
local notation "hu" => kpTraceCompletion.continuous (K := K)
local notation "λ₀" => kpLinearCompletionHaar u hu r
set_option hygiene false in
local notation "Y" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "I" => fun w => GeneralLinearGroup.integralSubgroup (Fin (r+1)) (kpNumberFieldIntegralRings (K := K) w)
variable (V : Finset (Global.FinitePlace K))
  [ms : ∀ w : KTheory.NumberFieldPlace K, MeasurableSpace (Subgroup.center ((Y) w))]
  (m : ∀ w, Measure (Subgroup.center ((Y) w))) (a : V → ℝ≥0)
  (μL : ∀ v : V, Measure (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v.val).Completion)) [∀ v, (μL v).IsHaarMeasure]

private local instance (p : Global.FinitePlace K) : ((λ₀) p).IsHaarMeasure :=
  (kpLinearCompletionChart p ((u) p) ((hu) p).1 ((hu) p).2 r).isHaarMeasure_map (localHaar K r p)

omit [CompactSpace (AdeleQuotient K)] in
theorem kpTraceCompletion.unique (v : Global.FinitePlace K) (j : FiniteCompletion K v ≃+* L v)
    (hj : Continuous j) (hjK : ∀ x : K, j (algebraMap K (FiniteCompletion K v) x) = algebraMap K (L v) x) :
    j = kpTraceCompletion v := by
  have he : ⇑j = ⇑(kpTraceCompletion v) := by
    apply (v.denseRange_algebraMap K).equalizer hj ((hu) v).1
    funext x
    rw [Function.comp_apply, Function.comp_apply, hjK]
    exact ((adicComparison v).symm_apply_eq.mpr (adicComparison_algebraMap v x).symm).symm
  exact RingEquiv.ext (congrFun he)

/-- Local scalars from the selected tests and the central volumes of the integral units. -/
def kpTraceLinearMultipliers (v : Global.FinitePlace K) : ℂ :=
  if h : v ∈ V then (a ⟨v,h⟩ : ℂ) else (kpTraceUnitScale (m (.inl v)) ((I) (.inl v)) : ℂ)

/-- The common scalar converting the cut operator trace into the product of
finite characters for `μL` times the archimedean trace. -/
def kpTraceLinearDistributionScale : ℂ :=
  (kpTraceLinearCompressionScale α c t * ∏ᶠ v, kpTraceLinearMultipliers V m a v) *
    ∏ v : V, (Measure.haarScalarFactor ((λ₀) v.val) (μL v) : ℂ)

theorem kpTraceLinearDistributionScale_ne_zero [DiscreteTopology (Γ.subgroupOf (Subgroup.center N))]
    [t.μ.IsHaarMeasure] [∀ w, BorelSpace (Subgroup.center ((Y) w))] [∀ w, (m w).IsHaarMeasure]
    [∀ w, T2Space ((Y) w)] (hc : c ≠ 0) (ha : ∀ v, 0 < a v) :
    kpTraceLinearDistributionScale α c t V m a μL ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero (kpTraceLinearCompressionScale_ne_zero α c t hc)
    (finprod_ne_zero fun v => ?_)) (Finset.prod_ne_zero_iff.mpr fun v _ => ?_)
  · unfold kpTraceLinearMultipliers
    split
    · exact_mod_cast (ha _).ne'
    · let w : KTheory.NumberFieldPlace K := .inl v
      have : T2Space (KTheory.placeCompletion K w) := inferInstanceAs (T2Space (L v))
      have ho : IsOpen ((I) w : Set ((Y) w)) := GeneralLinearGroup.isOpen_integralSubgroup _ _
        (isOpen_kpNumberFieldIntegralRings w)
      have hk : IsCompact ((I) w : Set ((Y) w)) := GeneralLinearGroup.isCompact_integralSubgroup _ _
        (isCompact_kpNumberFieldIntegralRings_inl v)
      have hp := (kpTraceLinearTailUnit_scale w (m w) 1 ho hk (fun _ _ => rfl)).1
      exact_mod_cast hp.ne'
  · exact_mod_cast (Measure.haarScalarFactor_pos_of_isHaarMeasure ((λ₀) v.val) (μL v)).ne'

omit [T2Space N] in
theorem kpTraceLinearDistributionScale_congr [DiscreteTopology (Γ.subgroupOf (Subgroup.center N))]
    (s : KPTraceCentralTest Γ) (hm : t.μ = s.μ) :
    kpTraceLinearDistributionScale α c t V m a μL = kpTraceLinearDistributionScale α c s V m a μL := by
  unfold kpTraceLinearDistributionScale
  rw [kpTraceLinearCompressionScale_congr α c t s hm]

variable (n : ℕ) [NeZero n]
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) n) (r+1)
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n (r+1)

private theorem distribution_change {G W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [SecondCountableTopology G] [AddCommGroup W] [Module ℂ W]
    (m₁ m₂ : Measure G) [m₁.IsHaarMeasure] [m₂.IsHaarMeasure]
    (π : Representation ℂ G W) (h : IsAdmissible π) (f : SchwartzBruhat G) :
    Character.distribution m₁ π h f = (Measure.haarScalarFactor m₁ m₂ : ℂ) * Character.distribution m₂ π h f := by
  rw [← BaseChange.distribution_smul_measure]
  congr 2
  exact Measure.isMulLeftInvariant_eq_smul _ _

set_option maxHeartbeats 7500000 in
/-- For a regular tensor with selected tests on `V` and normalized units
elsewhere, the cut trace separates with the prescribed local Haar measures. -/
theorem kpTraceLinearOperator.distribution [T2Space (AdelicGL K (r+1))] [∀ w, T2Space ((Y) w)]
    (S : KPLinearIndex K r) {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} (hχ : S.val.HasCentralCharacter χ)
    (hω : t.ω = kpTraceCuspidalCharacter r χ)
    {P : H →L[ℂ] H} (hP : kpTraceLinearOperator t.cut P)
    {F : ∀ w, (Y) w → ℂ} (ht : t.f = kpTraceAdelicLinearTest (Nat.succ_ne_zero r) n α c F)
    (hc : ∀ w, Continuous (F w)) (hk : ∀ w, HasCompactSupport (F w))
    (htail : ∀ᶠ w in cofinite, ∀ x, F w x = if x ∈ (J) w then 1 else 0)
    (hreg : kpTraceLinearRegularity F)
    (g : SmoothCompactKernel K (r+1)) (f : ∀ v : V, SchwartzBruhat (M v.val))
    (hi : ∀ v : V, ∀ y : (M) v.val, F (.inl v.val) y = (a v : ℂ) * f v y)
    (ho : ∀ v ∉ V, F (.inl v) = @KPTraceCoverData.scaledLinearUnit K _ _ r v (ms (.inl v)) (m (.inl v)))
    (hg : ∀ y, g.val.val y = ∏ w : NumberField.InfinitePlace K,
      F (.inr w) (Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval w) y))
    (hs : ∀ v ∉ V, ∃ φ : S.val.realization.Space, φ ≠ 0 ∧
      ∀ k ∈ FiniteAdelicGL.localIntegral K (r+1) v, S.val.realization.localRepresentation v k φ = φ)
    (j : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* L v) (hj : ∀ v, Continuous (j v))
    (hjK : ∀ v (x : K), j v (algebraMap K (FiniteCompletion K v) x) = algebraMap K (L v) x)
    (W : V → Type) [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
    (π : ∀ v : V, Representation ℂ (M v.val) (W v)) (hπ : ∀ v, IsAdmissible (π v))
    (hir : ∀ v, (π v).IsIrreducible)
    (h : ∀ v, IsCuspidalRealizationLocalComponent S.val v.val
      ((π v).comp (Matrix.GeneralLinearGroup.map (j v.val).toRingHom))) :
    KPTraceCoverData.linearClassWeight P (kpLinearClass S) =
      kpTraceLinearDistributionScale α c t V m a μL *
      ((∏ v : V, Character.distribution (μL v) (π v) (hπ v) (f v)) *
        operatorTrace (kpLinearInfiniteOperator S g)) := by
  have hj' : j = u := funext fun v => kpTraceCompletion.unique v (j v) (hj v) (hjK v)
  rw [hj'] at h
  obtain ⟨T,hT,_,s,hV,hS⟩ := (kpTraceLinearIndex.of_fixed S.val S.property hs).property
  rw [PositiveRankCuspidalClass.ofFixedRank_injective r hT] at hS
  let b := kpTraceLinearMultipliers V m a
  have hbo (v : Global.FinitePlace K) (hv : v ∉ V) :
      F (.inl v) = b v • kpTraceLinearTailUnit (.inl v) := by
    rw [ho v hv, show b v = _ from dite_eq_right hv]
    rfl
  have hb : ∀ᶠ v in cofinite, b v = 1 := by
    filter_upwards [Sum.inl_injective.tendsto_cofinite.eventually htail,
      V.finite_toSet.compl_mem_cofinite] with v hv hv'
    have h1 := hv 1
    rw [hbo v hv', Pi.smul_apply, smul_eq_mul, kpTraceLinearTailUnit, ite_eq_left (Subgroup.one_mem _),
      ite_eq_left (Subgroup.one_mem _), mul_one] at h1
    exact h1
  have he := kpTraceCompletion.tensor n V F b g f hb (by
    intro v y
    rw [hi v y, show b v.val = _ from dite_eq_left v.property]) hbo hg
  obtain ⟨ha,hl,v,hs'⟩ := hreg
  have h1 : ∀ᶠ w in cofinite, ∀ k ∈ (J) w, F w k = 1 :=
    htail.mono fun w hw k hk' => (hw k).trans (ite_eq_left hk')
  obtain ⟨hC,hK⟩ := kpTrace_linearTensor_test n hc hk htail
  have htest := ha.test n hk hl htail hC hK
  have hv := kpTraceLinearSupercusp.slices n v h1 hs' (hc _) (hk _)
  have heq := kpTraceLinearOperator.compression α c t u hu V S hχ hω hP
    (k := linearTensor Q F) ht hv htest g f _ he hS hV W π hπ hir h
  have hloc (v : V) : Character.distribution ((λ₀) v.val) (π v) (hπ v) (f v) =
      (Measure.haarScalarFactor ((λ₀) v.val) (μL v) : ℂ) * Character.distribution (μL v) (π v) (hπ v) (f v) := by
    have := LocalFieldTopology.generalLinear_secondCountableTopology (L v.val) (r+1)
    exact distribution_change _ _ _ _ _
  rw [heq, Finset.prod_congr rfl (fun v _ => hloc v), Finset.prod_mul_distrib,
    kpTraceLinearDistributionScale]
  simp only [mul_assoc, b]

end Langlands.KazhdanPatterson
