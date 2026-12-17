import Langlands.Covering.KazhdanPatterson.KPFixedCentreRestrictedPair
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTensorTrace
import Langlands.Covering.KazhdanPatterson.KPTraceRealizedOperator
import Langlands.Covering.KazhdanPatterson.KPTraceLinearRegularity

/-! # Operators for the full products of local central averages -/
set_option Elab.async false
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 7500000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction
namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
set_option maxRecDepth 8192
local notation "Z" => Subgroup.center (D).cocycle.Extension
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open scoped NNReal
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "ω" => fun χ => kpTraceLinearCharacter (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom
open BaseChange JacquetLanglands
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "σ" => C.rationalLift
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "P" => kpSplitCentreQuotientProjection D (Nat.succ_ne_zero r)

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
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
open GeneralLinearGroupPoints
local notation "μG₀" => Measure.map (normOneAdelicHomeomorph K (r+1))
  (Measure.haar : Measure (normOneSubgroup K GLG))
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) 1) (r+1)
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) 1 (r+1)
local notation "R" => kpTraceLinearQuotient (K := K) (Nat.succ_ne_zero r)
local notation "d" => kpTraceCoverSplit D C.levels C.proj (Nat.succ_ne_zero r)
  (fun a => Subtype.ext a.property)
local notation "H₀" => Lp ℂ 2 (canonicalMeasure K GLG)

private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels

variable [CompactSpace (AdeleQuotient K)]
  [MeasurableSpace (AdelicGL.determinantNormOne K (r+1))]
  [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}
  {F : ∀ i, GeneralLinear (r+1) (KTheory.placeCompletion K i) → ℂ}
  {U : ∀ i, (C.datum.localCocycle i).Extension → ℂ}

omit [CompactSpace (AdeleQuotient K)] [MeasurableSpace H] [MeasurableSpace M] in
/-- Convert factorizations by finite products on adelic tuples to the uniform
product conditions for the full tests. -/
theorem HasRestrictedPair.products (h : C.HasRestrictedPair χ Ω F U)
    {X : H → ℂ} {Y : M → ℂ} (hp : kpTraceFactoredPair D (Nat.succ_ne_zero r) C.ε.val F U X Y) :
    IsLinearProduct X F ∧ HasKPTestProduct ((q).comp (D).coverMap) Y U := by
  constructor
  · have hx : HasKPTestProduct R X F := by
      refine HasKPTestProduct.of_finprod (fun g => ?_) (h.1.level.mono fun _ hi => hi.2.1)
      refine (hp.1 (Q g)).trans ?_
      apply finprod_congr
      intro i
      rw [kpAdelicGLEval_kpNumberFieldAdelicLinearHomeomorph]
    exact hx.linear (Nat.succ_ne_zero r)
  · exact HasKPTestProduct.of_finprod hp.2.1 (h.2.level.mono fun _ hi => hi.2.1)

variable {δ : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hδ : IsKPQuotientRightInvariant C.datum C.rationalLift δ)

variable [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
  [DiscreteTopology (kpSplitCentreRationalSubgroup C.datum C.rationalLift)]

/-- A pair of products realized by trace-class cut operators. The ordinary
operator is required to have cuspidal image. -/
def HasProductCuts (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ)
    (μG : Measure M) [μG.IsHaarMeasure] [μG.IsMulRightInvariant] (F : ∀ i : V, (L) i → ℂ) (U : ∀ i : V, B i → ℂ)
    (s : KPTraceCentralTest Δ) (t : KPTraceCentralTest Γ)
    (A : H₀ →L[ℂ] H₀) (T : Lp ℂ 2 δ →L[ℂ] Lp ℂ 2 δ) : Prop :=
  C.HasRestrictedPair χ Ω F U ∧ s.ω = (ω) χ ∧
    (∀ (x : Z) (y : Subgroup.center M), q x.val = y.val → t.ω y = Ω x) ∧
    IsLinearProduct s.full F ∧ HasKPTestProduct ((q).comp (D).coverMap) t.full U ∧
    kpTraceLinearOperator s.cut A ∧ t.RealizesCut μG (kpSplitCentreQuotientAction D δ hδ) T ∧
    IsTraceClass T

variable [BorelSpace (AdelicGL.determinantNormOne K (r+1))] [IsFiniteMeasure δ]
  {μG : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)}
  [μG.IsHaarMeasure] [μG.IsMulRightInvariant]

/-- Local regularity of the original tensors supplies the operators needed
for the comparison of full products. -/
theorem RealizesTensor.exists_productCuts
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {α : Measure ℝ≥0ˣ} {ν : Measure (Subgroup.center H)} {ρ : Measure (Subgroup.center M)}
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {b t : ℂ} {ψ : Subgroup.center M →* ℂˣ}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η₀ : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    (h : C.RealizesTensor α ν ρ m p b t χ Ω ψ ξ η₀)
    [α.IsHaarMeasure] [α.IsMulRightInvariant]
    [∀ w, MeasurableSpace (B w)] (μᵥ : ∀ w : V, Measure (B w))
    {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (hf : kpTraceLinearRegularity f) (hg : C.CoverRegularity μᵥ u)
    (hfac : kpTraceTensorFactors D C.ε.val f u)
    (hr : C.HasRestrictedPair χ Ω (kpTensorCentralAverages m ξ f) (kpTensorCentralAverages p η₀ u))
    [∀ w, BorelSpace (B w)] [∀ w, (μᵥ w).IsHaarMeasure]
    [ν.IsHaarMeasure] [ρ.IsHaarMeasure] (hn : δ ≠ 0) :
    ∃ (s : KPTraceCentralTest Δ) (t' : KPTraceCentralTest Γ) (A : H₀ →L[ℂ] H₀)
      (T : Lp ℂ 2 δ →L[ℂ] Lp ℂ 2 δ),
      s.μ = ν ∧ t'.μ = ρ ∧ C.HasProductCuts hδ χ Ω μG
      (kpTensorCentralAverages m ξ f) (kpTensorCentralAverages p η₀ u) s t' A T := by
  let := kpTraceNormOneRational_discrete K (r+1)
  let := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj (Nat.succ_ne_zero r)
  obtain ⟨w,z,hw⟩ := C.exists_cutoffs (Nat.succ_ne_zero r) δ hδ hn inferInstance
  obtain ⟨ht,_,_,_,_,_,h₂,hsc,_,hlc,_,_,_,htm,hkm,hsm⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  let : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  let : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : T2Space H := Topology.IsEmbedding.subtypeVal.t2Space
  have hZ : IsClosed (Subgroup.center H : Set H) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  let : LocallyCompactSpace (Subgroup.center H) := hZ.locallyCompactSpace
  let : SecondCountableTopology (Subgroup.center H) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  obtain ⟨hX,hX',hY,hY',_,hp⟩ := h.2.2.2.2.2 f u hfac
  let s := (h.rational C).1.test ν hw.1 hX hX'
  let t' := (h.rational C).2.test ρ hw.2 hY hY'
  have hw' : ∀ (x : Z) (y : Subgroup.center M), q x.val = y.val → t'.ω y = Ω x := by
    intro x y hy
    have he : kpTraceCentreSnd d x = y := by
      apply Subtype.ext
      change (d x.val).2 = y.val
      rw [kpTraceCoverSplit_apply]
      exact hy
    rw [← he]
    exact h.2.2.1 x
  obtain ⟨hs,ht⟩ := hr.products C hp
  obtain ⟨A,hA,_⟩ := kpTraceLinearRegularity.word («V» := ∅) n α b ν
    (h.rational C).1.1 hw.1 hfac.1 hfac.2.1 hfac.2.2.1 hf
  obtain ⟨T,_,htr⟩ := h.exists_coverOperator C μᵥ hfac hg hw hδ hn μG
  obtain ⟨τ,hτ,W,hW⟩ := exists_kpSplitCentreQuotient_intertwiner D σ C.levels δ hδ hn μG
  obtain ⟨T',hT',hc,_⟩ := kpTraceOperatorTrace.realizesCut (t := t') htr
    (kpSplitCentreQuotientAction D δ hδ) τ hτ W hW
  exact ⟨s,t',A,T',rfl,rfl,hr,rfl,hw',hs,ht,hA,hT',hc⟩

private local instance (S : CuspidalOperatorRealization K r) :
    CompleteSpace (cuspidalRealizationClosure K r S) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- Comparison for product cuts attached to compatible characters under
the hypotheses on the source at infinity and the finite places. -/
theorem HasProductCuts.cofiniteTrace {s : KPTraceCentralTest Δ} {t : KPTraceCentralTest Γ}
    [s.μ.IsHaarMeasure] [t.μ.IsHaarMeasure] {A : H₀ →L[ℂ] H₀} {T : Lp ℂ 2 δ →L[ℂ] Lp ℂ 2 δ}
    (h : C.HasProductCuts hδ χ Ω μG F U s t A T)
    (e : ∀ v : HeightOneSpectrum (𝓞 K),
      FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (heK : ∀ v (x : K), e v (algebraMap K (FiniteCompletion K v) x) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion x)
    (S : CuspidalOperatorRealization K r) (hS : CuspidalPairPoles.IsTrivialOnSplitCentre S)
    (hinf : IsCuspidalRealizationSphericalAtInfinity S)
    (hloc : ∀ v, IsKPIrreducibleMeticLocalComponent n S v (e v))
    (hχ : S.HasCentralCharacter χ)
    (hΩ : IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω)
    {Y : Finset (Global.FinitePlace K)} {kind : InfiniteMatchKind}
    (hm : C.HasEllipticMatchingFactors Y F U kind)
    (ho : KPSphericalOrbitalTransferStatement) (hr : 2 ≤ r+1) (hμ : μG.map P = μG₀)
    (hn : δ ≠ 0) {X : Set (Submodule ℂ (Lp ℂ 2 δ))} (hX : IsKPSectorExpansion hδ C.ε.val Ω X) :
    C.HasCofiniteTrace hδ e S X t μG U (fun i => kpDiscreteTraceWeight X T i.val)
      (operatorTrace (kpLinearCompression K r A ⟨S,hS⟩)) := by
  obtain ⟨_,_,_,_,_,_,h₂,hsc,_,hlc,_,_,_,htm,hkm,hsm⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  let := kpTraceNormOneRational_discrete K (r+1)
  let : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : T2Space H := Topology.IsEmbedding.subtypeVal.t2Space
  obtain ⟨hp,hs,ht,hf,hu,hA,hT,hc⟩ := h
  obtain ⟨W,hW⟩ := hp.outsideUnits C (centralIdeleCharacter_positive_of_splitCentre hχ hS) hΩ
  have ha := C.eventually_tameTargetsOutside e S Ω he heK hS hinf hloc hχ hΩ
  exact hm.cofiniteTrace C hδ e S hW ho hr hμ (hs.symm ▸ hp.1) hf hA hn hΩ ht hp.2 hu hT hc hX hS ha

end KPTraceCoverData
end Langlands.KazhdanPatterson
