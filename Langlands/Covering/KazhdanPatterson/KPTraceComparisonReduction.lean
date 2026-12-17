import Langlands.Covering.KazhdanPatterson.KPTraceArchPowersStatement
import Langlands.Covering.KazhdanPatterson.KPTraceProjectionMeasure

/-! # Reduction of the trace comparison to two transfer assertions -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 18000000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction

/-- The two remaining hypotheses of the comparison via powers. -/
def KPTraceTransferInputs : Prop :=
  KPSphericalOrbitalTransferStatement ∧ KPTraceArchPowersStatement

private theorem centre_lc {X : Type} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [T2Space X] [LocallyCompactSpace X] : LocallyCompactSpace (Subgroup.center X) := by
  have h : IsClosed (Subgroup.center X : Set X) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  exact h.locallyCompactSpace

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
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Analysis Langlands.Analysis.OperatorIdeals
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
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open ArchimedeanGL HarmonicAnalysis
attribute [local instance] kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "R" => ∀ i : ↥(kpArchimedeanPlaces K), (B) i.val
variable {v₀ v₁ : Global.FinitePlace K}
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
private local instance (v : S₀) : MeasurableSpace ((G) v) := borel _
private local instance (v : S₀) : BorelSpace ((G) v) := ⟨rfl⟩
private local instance (v : S₀) : MeasurableSpace ((E) v) := borel _
private local instance (v : S₀) : BorelSpace ((E) v) := ⟨rfl⟩
private local instance (v : S₀) : MeasurableSpace ((F) v)ˣ := borel _
private local instance (v : S₀) : TotallyDisconnectedSpace ((G) v) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace _ _
variable {U₀ : S₀ → Type} [∀ v, AddCommGroup (U₀ v)] [∀ v, Module ℂ (U₀ v)]
variable [CompactSpace (AdeleQuotient K)]

/-- Make all auxiliary measure, character and test choices for fixed finite data. -/
theorem comparison_of_transfer (h : KPTraceTransferInputs) (hr : 0 < r)
    (S : KPLinearIndex K r) (hinf : IsCuspidalRealizationSphericalAtInfinity S.val)
    (hs : ∀ v ∉ S₀, ∃ φ : S.val.realization.Space, φ ≠ 0 ∧
      ∀ k ∈ FiniteAdelicGL.localIntegral K (r+1) v, S.val.realization.localRepresentation v k φ = φ)
    (hn : ∀ v ∉ S₀, HeightOneSpectrum.adicAbv K v (n : K) = 1)
    (h₀ : v₀ ∈ S₀) (h₁ : v₁ ∈ S₀) (hu : v₀ ≠ v₁)
    (e : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (heK : ∀ v (u : K), e v (algebraMap K (FiniteCompletion K v) u) =
      algebraMap K (HeightOneSpectrum.adicAbv K v).Completion u)
    (τ : ∀ v, Representation ℂ ((G) v) (U₀ v)) (hτ : ∀ v, IsAdmissible (τ v))
    (ω : ∀ v, ((F) v)ˣ →* ℂˣ) (hcomp : TraceComponents S e τ ω)
    (htors : ∀ v (z : rootsOfUnity n ((F) v)), ω v z.val = 1)
    (μL : ∀ v, Measure ((G) v)) [∀ v, (μL v).IsHaarMeasure]
    (μc : ∀ v, Measure ((E) v)) [∀ v, (μc v).IsHaarMeasure]
    (μZ : ∀ v, Measure ((F) v)ˣ) [∀ v, (μZ v).IsHaarMeasure]
    (μZt : ∀ v, Measure (Subgroup.center ((E) v))) [∀ v, (μZt v).IsHaarMeasure] :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    letI := (D).adelic_isTopologicalGroup C.levels
    ∀ {δ : Measure (KPAutomorphicQuotient D σ)} (hδ : IsKPQuotientRightInvariant D σ δ),
    δ ≠ 0 → IsFiniteMeasure δ →
    (∀ v : S₀, IsHomeomorph (C.traceLocalEquiv v.val).symm) →
    C.FiniteTraceIdentity e S.val v₀ v₁ τ hτ ω μL μc μZ μZt hδ := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  intro δ hδ hnδ hfin htop
  obtain ⟨χ,Ω,hχ,hΩ⟩ := C.exists_sourceCharacters S hinf hs e τ ω hcomp htors
  obtain ⟨_,_,_,_,_,_,h₂,hsc,_,hlc,_,_,_,htm,hkm,hsm⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  let : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  let : T2Space H := Topology.IsEmbedding.subtypeVal.t2Space
  let : LocallyCompactSpace (Subgroup.center H) := centre_lc
  let : LocallyCompactSpace (Subgroup.center M) := centre_lc
  let : MeasurableSpace H := borel _
  let : BorelSpace H := ⟨rfl⟩
  let : MeasurableSpace M := borel _
  let : BorelSpace M := ⟨rfl⟩
  obtain ⟨hδ₀,hδ₀'⟩ := kpTraceLinearUnitary.haar (K := K) (r := r)
  obtain ⟨μG,hμG,hμG',hmap⟩ := C.exists_projectionMeasure (μG₀)
  let : ∀ w : V, MeasurableSpace (Subgroup.center ((L) w)) := fun _ => borel _
  let : ∀ w : V, BorelSpace (Subgroup.center ((L) w)) := fun _ => ⟨rfl⟩
  let : ∀ w : V, MeasurableSpace (B w) := fun _ => borel _
  let : ∀ w : V, BorelSpace (B w) := fun _ => ⟨rfl⟩
  let : ∀ w : V, MeasurableSpace (Subgroup.center (B w)) := fun _ => borel _
  let : ∀ w : V, BorelSpace (Subgroup.center (B w)) := fun _ => ⟨rfl⟩
  let α : Measure ℝ≥0ˣ := Measure.haar
  let ν : Measure (Subgroup.center H) := Measure.haar
  let ρ : Measure (Subgroup.center M) := Measure.haar
  obtain ⟨m,p,b,t,hm,hp,hb,ht,hreal⟩ := C.exists_placeTensor α ν ρ
  obtain ⟨ψ,ξ,η₀,hplace,hpair⟩ := hreal χ Ω hΩ (centralIdeleCharacter_positive_of_splitCentre hχ S.property)
  let : Fintype ↥(kpArchimedeanPlaces K) := (Set.finite_range Sum.inr).fintype
  let : MeasurableSpace (R) := borel _
  let : BorelSpace (R) := ⟨rfl⟩
  obtain ⟨μᵥ,β,g,f,U,a,l,hμ,hβ,hpow⟩ := h.2 K n hζ r hr c C S hinf χ Ω hχ hΩ ξ η₀ hplace m p
  exact hpow.comparison C hpair μᵥ S hχ hs h.1 (Nat.succ_le_succ hr) hb ht hn h₀ h₁ hu
    e he heK τ hτ ω hcomp μL μc μZ μZt hδ hnδ hmap htop

end KPTraceCoverData

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
set_option synthInstance.maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Spherical orbital transfer at the finite places and matched powers at
infinity suffice for the full spectral comparison. -/
theorem KPTraceTransferInputs.comparison (h : KPTraceTransferInputs) : KPTraceComparisonStatement := by
  intro K _ _ _ n _ hζ r hr c hc ρ J hJ s hs hcoeff hTor top grp hOpen hπ ε hε e he heK
    δ hδ hnδ hfin S hS hinf S₀ v₀ v₁ h₀ h₁ hu hn hsph U₀ _ _ τ hτ ω hcomp
  let C : KPTraceCoverData hζ (r+1) c :=
    ⟨hc,ρ,hcoeff,hTor,J,hJ,s,hs,top,grp,hOpen,hπ,⟨ε,hε⟩⟩
  let T : KPLinearIndex K r := ⟨S,hS⟩
  have hτ₀ : KPTraceCoverData.TraceComponents T e τ ω :=
    fun v => ⟨(hcomp v).1,(hcomp v).2.1,(hcomp v).2.2.1⟩
  intro _ _ _ _ _ htop μL _ μc _ μZ _ μZt _
  exact C.comparison_of_transfer h hr T hinf hsph hn h₀ h₁ hu e he heK τ hτ ω hτ₀
    (fun v => (hcomp v).2.2.2) μL μc μZ μZt hδ hnδ hfin htop
end Langlands.KazhdanPatterson
