import Langlands.Covering.KazhdanPatterson.KPTraceLinearWeight

/-! # Positive weights for split actions and ordinary trace distributions -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory
open scoped NNReal

/-- A complex trace weight given by a strictly positive real number. -/
def IsKPPositiveWeight (z : ℂ) : Prop := ∃ a : ℝ, 0 < a ∧ z = (a : ℂ)

namespace IsKPPositiveWeight
variable {u v : ℂ}

theorem ne_zero (hu : IsKPPositiveWeight u) : u ≠ 0 := by
  obtain ⟨a,ha,rfl⟩ := hu
  exact Complex.ofReal_ne_zero.mpr ha.ne'

theorem real {a : ℝ} (ha : 0 < a) : IsKPPositiveWeight a := ⟨a, ha, rfl⟩

theorem nnreal {a : ℝ≥0} (ha : 0 < a) : IsKPPositiveWeight a := ⟨a, ha, by simp⟩

theorem one : IsKPPositiveWeight 1 := ⟨1, one_pos, by simp⟩

theorem mul (hu : IsKPPositiveWeight u) (hv : IsKPPositiveWeight v) :
    IsKPPositiveWeight (u * v) := by
  obtain ⟨a,ha,rfl⟩ := hu
  obtain ⟨b,hb,rfl⟩ := hv
  exact ⟨a*b,mul_pos ha hb, (Complex.ofReal_mul _ _).symm⟩

theorem inv (hu : IsKPPositiveWeight u) : IsKPPositiveWeight u⁻¹ := by
  obtain ⟨a,ha,rfl⟩ := hu
  exact ⟨a⁻¹,inv_pos.mpr ha, (Complex.ofReal_inv _).symm⟩

theorem prod {I : Type*} {s : Finset I} {f : I → ℂ} (h : ∀ i ∈ s, IsKPPositiveWeight (f i)) :
    IsKPPositiveWeight (∏ i ∈ s, f i) :=
  Finset.prod_induction _ _ (fun _ _ => mul) one h

theorem finprod {I : Type*} {f : I → ℂ} (h : ∀ i, IsKPPositiveWeight (f i)) :
    IsKPPositiveWeight (∏ᶠ i, f i) :=
  finprod_induction _ one (fun _ _ => mul) h

end IsKPPositiveWeight

section Split
variable {G P M : Type}
  [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [T2Space P]
  [LocallyCompactSpace P] [SecondCountableTopology P] [MeasurableSpace P] [BorelSpace P]
  [Group M] [TopologicalSpace M] [IsTopologicalGroup M] [T2Space M]
  [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
  (e : G ≃ₜ* P × M) (α : Measure P) [α.IsHaarMeasure] (μ : Measure M) [μ.IsHaarMeasure]
  {Γ : Subgroup M} (t : KPTraceCentralTest Γ)
omit [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [T2Space P] [LocallyCompactSpace P] [SecondCountableTopology P] in
theorem kpSplitActionScale_positive [DiscreteTopology (Γ.subgroupOf (Subgroup.center M))]
    [t.μ.IsHaarMeasure] (η : Measure G) [η.IsHaarMeasure] {c : ℂ} (hc : IsKPPositiveWeight c) :
    IsKPPositiveWeight (kpSplitActionScale e α μ t η c) := by
  have := e.symm.isHaarMeasure_map (α.prod μ)
  have hs := Measure.haarScalarFactor_pos_of_isHaarMeasure ((α.prod μ).map e.symm) η
  have hd : IsDiscrete ((Γ.subgroupOf (Subgroup.center M)) : Set (Subgroup.center M)) :=
    isDiscrete_iff_discreteTopology.mpr inferInstance
  have : SecondCountableTopology (Subgroup.center M) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have hZ : IsClosed (Subgroup.center M : Set M) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace (Subgroup.center M) := hZ.locallyCompactSpace
  have hv := t.cutoff.volume_pos t.μ hd (NeZero.ne _)
  rw [kpSplitActionScale, t.cutScalar_self, t.cutoff.volume t.μ hd]
  exact ((IsKPPositiveWeight.real hv).mul (IsKPPositiveWeight.real hs)).mul hc.inv

end Split
end Langlands.KazhdanPatterson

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

/-- All the factors converting the linear trace into finite distributions
preserve strict positivity of the weight. -/
theorem kpTraceLinearDistributionScale_positive [DiscreteTopology (Γ.subgroupOf (Subgroup.center N))]
    [t.μ.IsHaarMeasure] [∀ w, BorelSpace (Subgroup.center ((Y) w))] [∀ w, (m w).IsHaarMeasure]
    [∀ w, T2Space ((Y) w)] (hc : IsKPPositiveWeight c) (ha : ∀ v, 0 < a v) :
    IsKPPositiveWeight (kpTraceLinearDistributionScale α c t V m a μL) := by
  have hcomp : IsKPPositiveWeight (kpTraceLinearCompressionScale α c t) :=
    (kpSplitActionScale_positive ((e).trans d) α (δ) t (Measure.haar : Measure A) hc).mul
      (IsKPPositiveWeight.real (kpLinearFactors_commonScale K r).choose_spec.1).inv.inv
  refine (hcomp.mul (IsKPPositiveWeight.finprod fun v => ?_)).mul
    (IsKPPositiveWeight.prod fun v _ => ?_)
  · unfold kpTraceLinearMultipliers
    split
    · exact IsKPPositiveWeight.nnreal (ha _)
    · let w : KTheory.NumberFieldPlace K := .inl v
      have : T2Space (KTheory.placeCompletion K w) := inferInstanceAs (T2Space (L v))
      have ho : IsOpen ((I) w : Set ((Y) w)) := GeneralLinearGroup.isOpen_integralSubgroup _ _
        (isOpen_kpNumberFieldIntegralRings w)
      have hk : IsCompact ((I) w : Set ((Y) w)) := GeneralLinearGroup.isCompact_integralSubgroup _ _
        (isCompact_kpNumberFieldIntegralRings_inl v)
      have hp := (kpTraceLinearTailUnit_scale w (m w) 1 ho hk (fun _ _ => rfl)).1
      exact IsKPPositiveWeight.nnreal hp
  · exact IsKPPositiveWeight.nnreal (Measure.haarScalarFactor_pos_of_isHaarMeasure ((λ₀) v.val) (μL v))
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
open KPTraceCoverData
local notation "Γ" => adelicDeterminantNormOneRational K (r+1)
variable (n : ℕ) [NeZero n]

/-- A single positive real weight works simultaneously for all the ordinary
tests with the prescribed measures. -/
theorem exists_positiveKPTraceLinearWeight [T2Space (AdelicGL K (r+1))] [∀ w, T2Space ((Y) w)]
    [∀ w, BorelSpace (Subgroup.center ((Y) w))] [∀ w, (m w).IsHaarMeasure]
    (hc : IsKPPositiveWeight c) (ha : ∀ v, 0 < a v)
    (S : KPLinearIndex K r) {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} (hχ : S.val.HasCentralCharacter χ)
    (hφ : kpTraceRationalCharacter Γ (kpTraceCuspidalCharacter r χ))
    (ν : Measure (Subgroup.center N)) [ν.IsHaarMeasure] {w : Subgroup.center N → ℂ}
    (hw : kpTraceCutoff ((Γ).subgroupOf (Subgroup.center N)) w)
    (hs : ∀ v ∉ V, ∃ φ : S.val.realization.Space, φ ≠ 0 ∧
      ∀ k ∈ FiniteAdelicGL.localIntegral K (r+1) v, S.val.realization.localRepresentation v k φ = φ)
    (j : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* L v) (hj : ∀ v, Continuous (j v))
    (hjK : ∀ v (x : K), j v (algebraMap K (FiniteCompletion K v) x) = algebraMap K (L v) x)
    (W : V → Type) [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
    (π : ∀ v : V, Representation ℂ (M v.val) (W v)) (hπ : ∀ v, IsAdmissible (π v))
    (hir : ∀ v, (π v).IsIrreducible)
    (h : ∀ v, IsCuspidalRealizationLocalComponent S.val v.val
      ((π v).comp (Matrix.GeneralLinearGroup.map (j v.val).toRingHom))) :
    ∃ s : ℂ, IsKPPositiveWeight s ∧ KPTraceLinearWeight α c V m a n S χ ν w
      (fun f => ∏ v : V, Character.distribution (μL v) (π v) (hπ v) (f v)) s := by
  let := kpTraceNormOneRational_discrete K (r+1)
  let := discreteTopology_subgroupOf Γ (Subgroup.center N)
  let t₀ := hφ.test ν hw (continuous_zero : Continuous (0 : N → ℂ)) HasCompactSupport.zero
  have : t₀.μ.IsHaarMeasure := inferInstanceAs ν.IsHaarMeasure
  refine ⟨_,kpTraceLinearDistributionScale_positive α c t₀ V m a μL hc ha,?_⟩
  intro F hF hk ht hr g f hi ho hg X hX hXk P hP
  let t := hφ.test ν hw hX hXk
  rw [kpTraceLinearDistributionScale_congr α c t₀ V m a μL t rfl]
  exact kpTraceLinearOperator.distribution α c t V m a μL n S hχ rfl hP (F := F) rfl hF hk ht hr g f
    (fun v y => congrFun (hi v) y) ho (fun y => (hg y).symm) hs j hj hjK W π hπ hir h

end Langlands.KazhdanPatterson
