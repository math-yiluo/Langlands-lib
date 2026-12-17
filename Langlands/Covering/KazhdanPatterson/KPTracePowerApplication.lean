import Langlands.Covering.KazhdanPatterson.KPTraceFiniteIdentity
import Langlands.Covering.KazhdanPatterson.KPFixedCentreMatching

/-! # Matched powers imply the trace identity for fixed finite data -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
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
open BaseChange JacquetLanglands
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
local notation "σ" => C.rationalLift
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
variable {S₀ : Finset (Global.FinitePlace K)}
local notation "W" => {v // v ∉ S₀}
open Langlands.Correspondence Langlands.Unramified CompletionPadic KPSphericalCuspidalFamily
open GeneralLinear.Iwasawa (IsUniformizingElement)
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open ArchimedeanGL HarmonicAnalysis
attribute [local instance] kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "R" => ∀ i : ↥(kpArchimedeanPlaces K), (B) i.val
variable {v₀ v₁ : Global.FinitePlace K}
local notation "place₀" => fun v : W => (Sum.inl v.val : V)
local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
local notation "Δ" => ∀ w : W, ((σ₀) w).Extension →* rootsOfUnity n (HeightOneSpectrum.adicAbv K w.val).Completion
local notation "tame" => kpNumberFieldTamePlaces (K := K) n
local notation "F" => fun v : S₀ => (HeightOneSpectrum.adicAbv K v.1).Completion
local notation "G" => fun v : S₀ => GeneralLinear (r+1) ((F) v)
local notation "E" => fun v : S₀ => (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ).Extension
private local instance (v : Global.FinitePlace K) : Fintype (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion) :=
  Fintype.ofFinite _
variable [∀ v : S₀, TopologicalSpace (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension]
  [∀ v : S₀, IsTopologicalGroup (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension]
  [∀ v : S₀, T2Space (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension]
  [∀ v : S₀, LocallyCompactSpace (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension]
  [∀ v : S₀, TotallyDisconnectedSpace (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension]
variable [CompactSpace (AdeleQuotient K)] [Fintype ↥(kpArchimedeanPlaces K)]
  [MeasurableSpace (∀ i : ↥(kpArchimedeanPlaces K), (C.datum.localCocycle i.val).Extension)]
private local instance (v : S₀) : MeasurableSpace ((G) v) := borel _
private local instance (v : S₀) : BorelSpace ((G) v) := ⟨rfl⟩
private local instance (v : S₀) : MeasurableSpace ((E) v) := borel _
private local instance (v : S₀) : BorelSpace ((E) v) := ⟨rfl⟩
private local instance (v : S₀) : MeasurableSpace ((F) v)ˣ := borel _
private local instance (v : S₀) : TotallyDisconnectedSpace ((G) v) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace _ _
open Langlands.Classification (HasScalarCharacter)
variable {U₀ : S₀ → Type} [∀ v, AddCommGroup (U₀ v)] [∀ v, Module ℂ (U₀ v)]

/-- The selected ordinary components in the prescribed charts, with the
scalar characters used for the matching tests. -/
def TraceComponents (S : KPLinearIndex K r)
    (e : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (τ : ∀ v, Representation ℂ ((G) v) (U₀ v)) (ω : ∀ v, ((F) v)ˣ →* ℂˣ) : Prop :=
  ∀ v, (τ v).IsIrreducible ∧ IsCuspidalRealizationLocalComponent S.val v.val
    ((τ v).comp (Matrix.GeneralLinearGroup.map (e v.val).toRingHom)) ∧
    HasScalarCharacter (τ v) GeneralLinear.scalar (ω v)

/-- With the measure normalizations and matching powers fixed, every set of
prescribed finite components and tests gives the spectral identity. -/
theorem MatchedPowers.comparison [MeasurableSpace H] [MeasurableSpace M]
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {α : Measure ℝ≥0ˣ} {ν : Measure (Subgroup.center H)} {ρ : Measure (Subgroup.center M)}
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {b t : ℂ} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ} {ψ : Subgroup.center M →* ℂˣ}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η₀ : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    (h : C.RealizesTensor α ν ρ m p b t χ Ω ψ ξ η₀)
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w, (m w).IsHaarMeasure]
    [α.IsHaarMeasure] [α.IsMulRightInvariant]
    [∀ w, MeasurableSpace (B w)] (μᵥ : ∀ w : V, Measure (B w))
    (S : KPLinearIndex K r) (hχ : S.val.HasCentralCharacter χ)
    (hs : ∀ v ∉ S₀, ∃ φ : S.val.realization.Space, φ ≠ 0 ∧
      ∀ k ∈ FiniteAdelicGL.localIntegral K (r+1) v, S.val.realization.localRepresentation v k φ = φ)
    (horb : KPSphericalOrbitalTransferStatement) (hr : 2 ≤ r+1)
    (hb : b ≠ 0) (ht : t ≠ 0) (hn : ∀ v ∉ S₀, HeightOneSpectrum.adicAbv K v (n : K) = 1)
    (h₀ : v₀ ∈ S₀) (h₁ : v₁ ∈ S₀) (hu : v₀ ≠ v₁)
    (e : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (heK : ∀ v (u : K), e v (algebraMap K (FiniteCompletion K v) u) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion u)
    (τ : ∀ v, Representation ℂ ((G) v) (U₀ v)) (hτ : ∀ v, IsAdmissible (τ v))
    (ω : ∀ v, ((F) v)ˣ →* ℂˣ) (hcomp : TraceComponents S e τ ω)
    (μL : ∀ v, Measure ((G) v)) [∀ v, (μL v).IsHaarMeasure]
    (μc : ∀ v, Measure ((E) v)) [∀ v, (μc v).IsHaarMeasure]
    (μZ : ∀ v, Measure ((F) v)ˣ) [∀ v, (μZ v).IsHaarMeasure]
    (μZt : ∀ v, Measure (Subgroup.center ((E) v))) [∀ v, (μZt v).IsHaarMeasure]
    {β : Measure (R)} {g : ℕ → SmoothCompactKernel K (r+1)}
    {f : ℕ → ∀ w : V, (L) w → ℂ} {U : ℕ → ∀ w : V, B w → ℂ} {x y : ℝ}
    (hp : C.MatchedPowers S β m p ξ η₀ μᵥ g f U x y) :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    letI := (D).adelic_isTopologicalGroup C.levels
    ∀ [∀ w : V, BorelSpace (Subgroup.center (B w))] [∀ w, (p w).IsHaarMeasure]
      [∀ w, BorelSpace (B w)] [∀ w, (μᵥ w).IsHaarMeasure]
      [BorelSpace (R)] [β.IsHaarMeasure]
      [BorelSpace M] [BorelSpace H] [ν.IsHaarMeasure] [ρ.IsHaarMeasure]
      {δ : Measure (KPAutomorphicQuotient D σ)} (hδ : IsKPQuotientRightInvariant D σ δ),
    δ ≠ 0 → ∀ [IsFiniteMeasure δ] {μG : Measure M} [μG.IsHaarMeasure] [μG.IsMulRightInvariant],
    μG.map P = μG₀ →
    (∀ v : S₀, IsHomeomorph (C.traceLocalEquiv v.val).symm) →
    C.FiniteTraceIdentity e S.val v₀ v₁ τ hτ ω μL μc μZ μZt hδ := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  intro _ _ _ _ _ _ _ _ _ _ δ hδ hδn hfin μG _ _ hμ htop
  obtain ⟨ht₂,_,_,_,_,_,htH,hsc,_,hlc,_⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  let : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : T2Space H := Topology.IsEmbedding.subtypeVal.t2Space
  have := (kpTraceLinearUnitary.haar (K := K) (r := r)).1
  obtain ⟨w,z,hw⟩ := C.exists_cutoffs (Nat.succ_ne_zero r) δ hδ hδn hfin
  obtain ⟨T₀,δ₀,hΔ⟩ := h.exists_correctedPlaces C hχ hn hs
  have hω (v : S₀) := (hcomp v).2.1.scalar_eq_place v.val hχ (hcomp v).2.2 (he v.val).2 (heK v.val)
  obtain ⟨a,l,ha⟩ := h.exists_selectedScales C v₀ v₁ ω hω htop μZ μZt
  obtain ⟨j,hj,hj'⟩ := exists_kpTraceLinearWeight α b S₀ m a μL n hb (fun v => (ha v).1) S hχ
    (h.rational C).1 ν hw.1 hs e (fun v => (he v).1) heK U₀ τ hτ (fun v => (hcomp v).1)
    (fun v => (hcomp v).2.1)
  obtain ⟨k,hk,hk'⟩ := hΔ.exists_weightFormula C h ht hw μG β μc l (fun v => (ha v).2.1) htop
  obtain ⟨𝓑,hi,ho,hd⟩ := exists_orthogonal_irreducible_family (kpL2RightAction δ hδ)
    (fun g x => (kpL2RightTranslate δ hδ g).norm_map x)
  have hv (v : W) : (place₀) v ∈ tame := hn v.val v.property
  let G₀ := fun v : W => ((σ₀) v).Extension
  let S₁ := fun v : W => C.tameSplit v.val (hv v)
  let : ∀ v, TopologicalSpace (G₀ v) := fun v => (S₁ v).topology
  have : ∀ v, IsTopologicalGroup (G₀ v) := fun v => (S₁ v).isTopologicalGroup
  have : ∀ v, LocallyCompactSpace (G₀ v) := fun v => by
    have := LocalFieldTopology.generalLinear_locallyCompactSpace (HeightOneSpectrum.adicAbv K v.val).Completion (r+1)
    exact (S₁ v).locallyCompactSpace
  let : ∀ v, MeasurableSpace (G₀ v) := fun _ => borel _
  have : ∀ v, BorelSpace (G₀ v) := fun _ => ⟨rfl⟩
  let μt : ∀ v, Measure (G₀ v) := fun _ => Measure.haar
  have : ∀ v, (μt v).IsHaarMeasure := fun _ => by unfold μt; infer_instance
  have hgen (v : W) : ∃ ϖ : (HeightOneSpectrum.adicAbv K v.val).Completionˣ,
      IsUniformizingElement (ValuativeRel.valuation _) ϖ ∧
      HasKPStandardGenerators (HeightOneSpectrum.adicAbv K v.val).Completion r ϖ := by
    have : CharZero (HeightOneSpectrum.adicAbv K v.val).Completion :=
      charZero_of_injective_algebraMap (algebraMap K (HeightOneSpectrum.adicAbv K v.val).Completion).injective
    exact exists_kpStandardGenerators _ r
  choose ϖ hϖ hg using hgen
  let idx := kpTraceLinearIndex.of_fixed S.val S.property hs
  let J := hΔ.fiber C idx hδ μt ϖ 𝓑
  have hlift := hΔ.lift_on_fiber C e S.val idx rfl he heK S.property hχ h.1 hδ μt ϖ hϖ hg 𝓑
  apply FinitePowerSum.comparison C hu e S.val τ hτ (fun v => (hcomp v).1) ω μL μc μZ μZt hδ hfin
    htop (fun i : J => i.val.val.val) (fun i => i.val.val.property.2.1) hlift
  exact hp.finiteSum C h μᵥ S hχ hs horb hr hΔ hw h₀ h₁ ha μc hj hk hj' hδ hδn hμ hk' μt ϖ hϖ hi ho hd

end KPTraceCoverData
end Langlands.KazhdanPatterson
