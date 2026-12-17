import Langlands.Covering.KazhdanPatterson.KPFixedCentreIsolatedTrace

/-! # The trace on all almost-everywhere lifts in the given sector -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8192
set_option quotPrecheck false
open Filter _root_.MeasureTheory
open scoped Classical Topology

private theorem cofinite_sum {I P : Type*} (L : P → I → Prop) {w : I → ℂ} {z : ℂ}
    (hw : Summable w)
    (h : ∀ᶠ V : Finset P in atTop, HasSum (fun i => if ∀ v ∉ V, L v i then w i else 0) z) :
    HasSum (fun i => if ∀ᶠ v in cofinite, L v i then w i else 0) z := by
  let f := fun (V : Finset P) i => if ∀ v ∉ V, L v i then w i else 0
  let g := fun i => if ∀ᶠ v in cofinite, L v i then w i else 0
  have hp (i : I) : Tendsto (fun V => f V i) atTop (𝓝 (g i)) := by
    refine tendsto_const_nhds.congr' ?_
    by_cases hi : ∀ᶠ v in cofinite, L v i
    · have hu := eventually_cofinite.mp hi
      filter_upwards [eventually_ge_atTop hu.toFinset] with V hV
      have he : ∀ v ∉ V, L v i := fun v hv =>
        not_not.mp (fun hn => hv (hV (hu.mem_toFinset.mpr hn)))
      exact (ite_eq_left hi).trans (ite_eq_left he).symm
    · filter_upwards with V
      have hn : ¬ ∀ v ∉ V, L v i := fun hV =>
        hi (by filter_upwards [V.finite_toSet.compl_mem_cofinite] with v hv; exact hV v hv)
      exact (ite_eq_right hi).trans (ite_eq_right hn).symm
  have hb : ∀ᶠ V in atTop, ∀ i, ‖f V i‖ ≤ ‖w i‖ := by
    filter_upwards with V i
    unfold f
    split <;> simp
  have ht := tendsto_tsum_of_dominated_convergence hw.norm hp hb
  have hz : Tendsto (fun V => ∑' i, f V i) atTop (𝓝 z) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h] with V hV
    exact hV.tsum_eq.symm
  have hs : Summable g := by
    refine Summable.of_norm_bounded hw.norm fun i => ?_
    unfold g
    split <;> simp
  exact (tendsto_nhds_unique ht hz) ▸ hs.hasSum

namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory Filter Langlands.Global NumberField IsDedekindDomain Langlands.Automorphic
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Correspondence Langlands.Unramified
open Langlands.BaseChange Langlands.TraceFormula Langlands.Analysis Langlands.Analysis.OperatorIdeals
open NormalizedTwoCocycle.Extension (inl)
open scoped Classical

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)

local notation "M" => C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift C.datum)

private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

local notation "P" => KTheory.NumberFieldPlace K
local notation "Γ" => kpSplitCentreRationalSubgroup C.datum C.rationalLift
open Langlands.JacquetLanglands Langlands.GroupScheme
local notation "D" => C.datum
local notation "σ" => C.rationalLift
local notation "N" => AdelicGL.determinantNormOne K (r+1)
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "π" => kpSplitCentreQuotientProjection D (Nat.succ_ne_zero r)
variable {Y V : Finset (Global.FinitePlace K)}
  {f : ∀ w : KTheory.NumberFieldPlace K, GeneralLinear (r+1) (KTheory.placeCompletion K w) → ℂ}
  {F : ∀ w, (C.datum.localCocycle w).Extension → ℂ}

variable [T2Space (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [LocallyCompactSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [SecondCountableTopology (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [DiscreteTopology (kpSplitCentreRationalSubgroup C.datum C.rationalLift)]
  {dg : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)}
  [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
variable [CompactSpace (AdeleQuotient K)]
  {t : KPTraceCentralTest (kpSplitCentreRationalSubgroup C.datum C.rationalLift)}
  [t.μ.IsHaarMeasure] {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}
  {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
local notation "Z" => Subgroup.center C.datum.cocycle.Extension
local notation "H" => Lp ℂ 2 ν
variable (e : ∀ v : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
  (S : CuspidalOperatorRealization K r) {B : Set (Submodule ℂ (Lp ℂ 2 ν))}

local notation "Lift" => fun v => IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property e ν hν S

/-- Sum the weights of a given test across all lifts at almost all finite
places. No choice of a common exceptional set occurs in this sum. -/
def HasCofiniteTrace (B : Set (Submodule ℂ H))
    (t : KPTraceCentralTest Γ) (dg : Measure M) (F : ∀ i, (C.datum.localCocycle i).Extension → ℂ)
    (w : B → ℂ) (z : ℂ) : Prop :=
  HasKPSectorWeights hν B t dg F w ∧ Summable w ∧
    HasSum (fun j : B => if ∀ᶠ v in cofinite, (Lift) v j.val then w j else 0) z

variable {w : B → ℂ} {z : ℂ}

section Limit
omit [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] [BorelSpace M]
omit [DiscreteTopology Γ] [dg.IsHaarMeasure] [dg.IsMulRightInvariant] [t.μ.IsHaarMeasure]
  [IsFiniteMeasure ν] in
theorem cofiniteTrace_of_eventually_isolated
    (h : ∀ᶠ V in atTop, C.HasIsolatedTrace hν e S V B t dg F w z) :
    C.HasCofiniteTrace hν e S B t dg F w z := by
  obtain ⟨_,ht,hw,_⟩ := h.exists
  refine ⟨ht,hw, cofinite_sum (fun v (i : B) => (Lift) v i.val) hw ?_⟩
  filter_upwards [h] with V hV
  refine hV.2.2.congr_fun fun i => ?_
  have he : C.LiftsOutside e S hν V i.val ↔ ∀ v ∉ V, (Lift) v i.val :=
    ⟨fun h v hv => h ⟨v,hv⟩, fun h v => h v.val v.property⟩
  simp only [he]

omit [DiscreteTopology Γ] [dg.IsHaarMeasure] [dg.IsMulRightInvariant] [t.μ.IsHaarMeasure]
  [IsFiniteMeasure ν] in
theorem HasCofiniteTrace.exists_lift (h : C.HasCofiniteTrace hν e S B t dg F w z)
    (hz : z ≠ 0) : ∃ j : B, (∀ᶠ v in cofinite, (Lift) v j.val) ∧ w j ≠ 0 := by
  by_contra hn
  apply hz
  apply h.2.2.unique
  refine (show HasSum (fun _ : B => (0 : ℂ)) 0 from hasSum_zero).congr_fun fun j => ?_
  split
  · rename_i hj
    exact not_not.mp fun hw => hn ⟨j,hj,hw⟩
  · rfl
end Limit


attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation
open scoped _root_.CategoryTheory.MonObj

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
open KPSphericalCuspidalFamily Classical
set_option maxRecDepth 8192
set_option maxHeartbeats 6500000
set_option quotPrecheck false
open Filter _root_.MeasureTheory.Measure kpTraceCentreCoordinates GeneralLinearGroupPoints
local notation "δ" => Measure.map (normOneAdelicHomeomorph K (r+1))
  (Measure.haar : Measure (normOneSubgroup K GLG))
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) 1) (r+1)
local notation "H₀" => Lp ℂ 2 (canonicalMeasure K GLG)
variable [T2Space (AdelicGL.determinantNormOne K (r+1))]
  [LocallyCompactSpace (AdelicGL.determinantNormOne K (r+1))]
  [SecondCountableTopology (AdelicGL.determinantNormOne K (r+1))]
  [MeasurableSpace (AdelicGL.determinantNormOne K (r+1))]
  [BorelSpace (AdelicGL.determinantNormOne K (r+1))]
  [DiscreteTopology (adelicDeterminantNormOneRational K (r+1))]
  {s : KPTraceCentralTest (adelicDeterminantNormOneRational K (r+1))} [s.μ.IsHaarMeasure]

private local instance (R : CuspidalOperatorRealization K r) :
    CompleteSpace (cuspidalRealizationClosure K r R) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The ordinary compression trace equals the total on all almost-everywhere
lifts, with one fixed test on each side. -/
theorem HasEllipticMatchingFactors.cofiniteTrace {kind : InfiniteMatchKind}
    (hm : C.HasEllipticMatchingFactors Y f F kind)
    (hu : C.HasOutsideUnits V f F)
    (ho : KPSphericalOrbitalTransferStatement) (hr : 2 ≤ r+1) (hμ : dg.map π = δ)
    (hf : IsKPRestrictedTest J (kpTraceLinearRestriction (Nat.succ_ne_zero r) s.ω) f)
    (hs : IsLinearProduct s.full f) {T : H₀ →L[ℂ] H₀} (hT : kpTraceLinearOperator s.cut T)
    (hne : ν ≠ 0) {ω : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ}
    (hΩ : IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val ω Ω)
    (hw : ∀ (z : Z) (y : Subgroup.center M), q z.val = y.val → t.ω y = Ω z)
    (hF : IsKPRestrictedTest C.datum.liftedLevel (kpTraceCoverRestriction C.datum Ω) F)
    (hp : HasKPTestProduct ((q).comp C.datum.coverMap) t.full F)
    {A : H →L[ℂ] H} (hA : t.RealizesCut dg (kpSplitCentreQuotientAction D ν hν) A)
    (hc : IsTraceClass A) (hB : IsKPSectorExpansion hν C.ε.val Ω B)
    (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (ha : ∀ᶠ U in atTop, C.HasTameTargetsOutside e S Ω U) :
    C.HasCofiniteTrace hν e S B t dg F (fun j => kpDiscreteTraceWeight B A j.val)
      (operatorTrace (kpLinearCompression K r T ⟨S,hS⟩)) := by
  apply cofiniteTrace_of_eventually_isolated
  filter_upwards [ha, eventually_ge_atTop V, eventually_ge_atTop Y] with U haU hV hY
  have hu' : C.HasOutsideUnits U f F := fun i => hu ⟨i.val,fun hi => i.property (hV hi)⟩
  exact hm.isolatedTrace C hν e S hY hu' ho hr hμ hf hs hT hne hΩ.2.1 hΩ.2.2.2.2.1
    hΩ.2.2.2.1 hw hF hp hA hc hB hS haU

end Langlands.KazhdanPatterson.KPTraceCoverData
