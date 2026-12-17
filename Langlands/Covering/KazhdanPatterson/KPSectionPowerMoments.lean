import Langlands.Covering.KazhdanPatterson.KPSectionPowerFamily
import Langlands.Covering.KazhdanPatterson.KPSectionCoverSplit
import Langlands.Covering.KazhdanPatterson.KPTraceGoodDescent

/-! # Character moments for paired tensors with one supercuspidal place -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal Classical Matrix.Norms.Operator
namespace Langlands.KazhdanPatterson.KPArchRadial
open Global Global.AdelicGroupPoints GroupScheme Global.RestrictionSplitCentre
open Automorphic Automorphic.GroupSchemeFunctions TraceFormula Analysis.OperatorIdeals
open Global.PositiveRealTorus HarmonicAnalysis Hecke ProductAssembly RealReductive
open _root_.MeasureTheory.Measure NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open DiscreteHeckeIsolation GeneralLinearGroupPoints CompletionPadic JacquetLanglands
open kpTraceCentreCoordinates
attribute [local instance] associatedSpectrumRationalGroup associatedSpectrumContinuousGroup
  associatedSpectrumSmoothGroup associatedSpectrumFormsGroup associatedSpectrumStableGroup
  associatedSpectrumOperatorGroup finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
open NormalizedTwoCocycle.Extension (projection)
open GeneralLinear Filter
attribute [local instance] trivialCoefficientAction
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩

/-- A moment expansion whose local factors are scalar multiples of individual
irreducible admissible distribution characters. -/
def HasCharacterMoments {X : Type*} {Y : Type} [Group Y] [TopologicalSpace Y]
    [IsTopologicalGroup Y] [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (m : Measure Y) [IsHaarMeasure m] (a : X → SchwartzBruhat Y)
    {N : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [T2Space N]
    [LocallyCompactSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
    (Δ : Subgroup N) [DiscreteTopology Δ] (δ : Measure N) [IsHaarMeasure δ] [IsMulRightInvariant δ]
    (F : X → ℕ → N → ℂ) : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (I : Type) (P : I → X → ℂ), (∀ i, IsSectionCharacter m a (P i)) ∧ HasOperatorMoments H Δ δ P F

variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  {C : KPTraceCoverData hζ (r+1) c}
  [MeasurableSpace (GeneralLinear (r+1) ℂ)] [BorelSpace (GeneralLinear (r+1) ℂ)]
  {dm : Measure (GeneralLinear (r+1) ℂ)} [IsHaarMeasure dm]
  {R : NumberField.InfinitePlace K → ℝ}
local notation "V" => KTheory.NumberFieldPlace K
local notation "W" => Global.FinitePlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "E" => fun w => (C.datum.localCocycle w).Extension
local notation "D" => C.datum
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n (r+1)
variable {X : Type*} {v : Global.FinitePlace K} {x₀ : X}
  {f : X → ℕ → ∀ w : KTheory.NumberFieldPlace K, GeneralLinear (r+1) (KTheory.placeCompletion K w) → ℂ}
  {u : X → ℕ → ∀ w : KTheory.NumberFieldPlace K, (C.datum.localCocycle w).Extension → ℂ}

namespace IsPowerSectionFamily
variable (h : IsPowerSectionFamily C dm R v x₀ f u) {w : Global.FinitePlace K} (hw : w ≠ v)
  (α : Measure ℝ≥0ˣ) [IsHaarMeasure α] (z : ℂ)
include h hw
local notation "G" => GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r+1)) (CommRingCat.of K)
local notation "N" => AdelicGL.determinantNormOne K (r+1)
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "δ" => Measure.map (normOneAdelicHomeomorph K (r+1))
  (Measure.haar : Measure (normOneSubgroup K GLG))
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) n) (r+1)
local notation "hr" => Nat.succ_ne_zero r

section Linear
private local instance : T2Space G := LocalFieldTopology.generalLinear_t2Space _ _
private local instance : LocallyCompactSpace G := LocalFieldTopology.generalLinear_locallyCompactSpace _ _
private local instance : TotallyDisconnectedSpace G := LocalFieldTopology.generalLinear_totallyDisconnectedSpace _ _
private local instance : SecondCountableTopology G := LocalFieldTopology.generalLinear_secondCountableTopology _ _

theorem linearMoments [CompactSpace (AdeleQuotient K)]
    [T2Space N] [LocallyCompactSpace N] [SecondCountableTopology N]
    [MeasurableSpace N] [BorelSpace N] [DiscreteTopology Δ]
    [(δ).IsHaarMeasure] [(δ).IsMulRightInvariant]
    [MeasurableSpace G] [BorelSpace G] (m : Measure G) [IsHaarMeasure m] [IsInvInvariant m]
    (a : X → SchwartzBruhat G) (ha : ∀ x, f x 0 (.inl v) = (a x : G → ℂ))
    (hs : kpTraceLinearAt (f x₀ 0) w) :
    HasCharacterMoments m a Δ δ (fun x i => kpTraceAdelicLinearTest hr n α z (f x i)) := by
  let := C.topology
  have := C.group
  obtain ⟨hl,_,_,_,_,_,hg,_⟩ := C.tensorTopology hr
  obtain ⟨k,hk,he,hp⟩ := h.linear a ha
  have ht : HasLinearSectionTests v k a := by
    intro x i
    rw [hk]
    obtain ⟨ht,hu,hc,_⟩ := h.pair x i
    obtain ⟨hc',hk'⟩ := kpTrace_linearTensor_test n hu.1 hu.2.1 hu.2.2.1
    have h1 : ∀ᶠ t in cofinite, ∀ g ∈ (J) t, f x i t g = 1 :=
      hu.2.2.1.mono fun _ hy g hg => (hy g).trans (ite_eq_left hg)
    refine ⟨ht.linearSmooth.test n hu.2.1 hc hu.2.2.1 hc' hk',w,
      kpTraceLinearSupercusp.slices n w h1 ?_ (hu.1 _) (hu.2.1 _)⟩
    rw [h.linear_fixed,h.linear_away w hw]
    exact hs
  obtain ⟨P,hP,hM⟩ := linearSectionMoments v α z m ht (archLinearPower dm n R)
    (archLinearPower_smooth K (r+1) dm n R 0) (by
      intro _ _ m' _
      obtain ⟨b,hb⟩ := archLinearPower_scaled dm n m'
      exact ⟨b,hb R⟩) he hp
  simp_rw [hk] at hM
  exact ⟨_,_,_,_,_,P,hP,hM⟩
end Linear

local notation "τ" => kpFinitePlaceTwistedCocycle hζ w c C.hc C.ρ
local notation "e" => WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs w
local notation "σ" => C.rationalLift
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "hA" => fun a : rootsOfUnity n K => Subtype.ext a.property
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "T" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "B" => (T).Extension
local notation "j" => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs

variable (hs : ∃ S : LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ w c C.hc C.ρ)),
    letI := S.topology
    letI : MeasurableSpace (kpFinitePlaceTwistedCocycle hζ w c C.hc C.ρ).Extension := borel _
    ∃ a, u x₀ 0 (.inl w) = a ∘ WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs w ∧
      IsCoverSupercuspForm (kpFinitePlaceTwistedCocycle hζ w c C.hc C.ρ) a)
include hs

theorem coverProduct (x : X) (i : ℕ) :
    letI := C.topology
    letI := C.group
    IsCoverSectionProduct D C.levels C.proj σ ((D).restrictedTensor (u x i)) := by
  let := C.topology
  have := C.group
  obtain ⟨_,_,_,ht,hl,hc,_⟩ := C.tensorTopology hr
  let : ∀ t : V, MeasurableSpace ((E) t) := fun _ => borel _
  have : ∀ t : V, BorelSpace ((E) t) := fun _ => ⟨rfl⟩
  let m : ∀ t : V, Measure ((E) t) := fun _ => Measure.haar
  have : ∀ t, IsHaarMeasure (m t) := fun t => by unfold m; infer_instance
  have hm (t : V) := kpTrace_local_cover_Haar D C.proj t (m t)
  have : ∀ t, SigmaFinite (m t) := fun t => (hm t).1
  have : ∀ t, IsInvInvariant (m t) := fun t => (hm t).2.2
  obtain ⟨S,hS⟩ := hs
  let := S.topology
  have := S.isTopologicalGroup
  let : MeasurableSpace (τ).Extension := borel _
  have : BorelSpace (τ).Extension := ⟨rfl⟩
  obtain ⟨a,ha,hs'⟩ := hS
  obtain ⟨hp,hf,_,hu⟩ := h.pair x i
  have he : u x i (.inl w) = a ∘ e := by rw [h.cover_fixed,h.cover_away w hw,ha]
  have hsc := hf.supercuspTensor D C.levels C.proj e m hu (hp.convolution m) he hs'
  exact isCoverSectionProduct_of_tensor D C.levels C.proj σ e m hsc (hp.smooth hu)
    (C.isHomeomorph_twisted w S) (WeilHilbertSymbol.kpTraceTwistedEquiv_right hζ c C.hc C.ρ C.hJ C.s C.hs w)

theorem coverMoments (S : LocalSplitData (projection T)) :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    letI := (D).adelic_isTopologicalGroup C.levels
    letI := S.topology
    letI := S.isTopologicalGroup
    letI : T2Space G := LocalFieldTopology.generalLinear_t2Space _ _
    letI : LocallyCompactSpace G := LocalFieldTopology.generalLinear_locallyCompactSpace _ _
    letI : TotallyDisconnectedSpace G := LocalFieldTopology.generalLinear_totallyDisconnectedSpace _ _
    letI : T2Space B := S.t2Space
    letI : LocallyCompactSpace B := S.locallyCompactSpace
    letI : TotallyDisconnectedSpace B := S.totallyDisconnectedSpace
    ∀ {ν : Measure (KPAutomorphicQuotient D σ)} (_hν : IsKPQuotientRightInvariant D σ ν),
    ν ≠ 0 → ∀ [IsFiniteMeasure ν]
      [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] [DiscreteTopology Γ]
      [MeasurableSpace M] [BorelSpace M] (dM : Measure M) [IsHaarMeasure dM] [IsMulRightInvariant dM]
      [MeasurableSpace B] [BorelSpace B] (m : Measure B) [IsHaarMeasure m] [IsInvInvariant m]
      (a : X → SchwartzBruhat B), (∀ x, u x 0 (.inl v) = a x ∘ C.traceLocalHomeomorph v S) →
    HasCharacterMoments m a Γ dM
      (fun x i => kpTraceAdelicCoverTest D C.levels C.proj hr hA α z (u x i)) := by
  let := C.topology
  have := C.group
  let := (D).adelicTopology
  have := (D).adelic_isTopologicalGroup C.levels
  let := S.topology
  have := S.isTopologicalGroup
  have : T2Space G := LocalFieldTopology.generalLinear_t2Space _ _
  have : LocallyCompactSpace G := LocalFieldTopology.generalLinear_locallyCompactSpace _ _
  have : TotallyDisconnectedSpace G := LocalFieldTopology.generalLinear_totallyDisconnectedSpace _ _
  have : T2Space B := S.t2Space
  have : LocallyCompactSpace B := S.locallyCompactSpace
  have : TotallyDisconnectedSpace B := S.totallyDisconnectedSpace
  intro ν hν hn _ _ _ _ _ _ _ dM _ _ _ _ m _ _ a ha
  let : Fintype (rootsOfUnity n K) := Fintype.ofFinite _
  obtain ⟨k,hk,he,hp⟩ := h.cover S a ha
  obtain ⟨b,hb⟩ := coverSectionTrace D C.levels C.proj σ hσ hν hr hA hn α z dM k a (by
    intro x i
    rw [hk]
    exact h.coverProduct hw hs x i)
  have hc : Continuous j := by
    have hj : j = ((D).localEmbedding (.inl v)).comp (C.traceLocalHomeomorph v S).symm.toMonoidHom :=
      MonoidHom.ext (C.traceLocalEquiv_embedding v)
    rw [hj]
    exact ((D).continuous_localEmbedding C.levels _).comp (C.traceLocalHomeomorph v S).symm.continuous
  have : SecondCountableTopology ((E) (.inl v)) := (C.tensorTopology hr).2.2.2.2.1 _
  have : SecondCountableTopology B :=
    (C.traceLocalHomeomorph v S).symm.toHomeomorph.isEmbedding.secondCountableTopology
  obtain ⟨Y,hY,I,P,hP,hM⟩ := coverSectionMoments hσ hν m j hr hA hn hb
    (coverSectionModel C v S hν) (archCoverPower C dm R) (archCoverPower_slices C dm R 0)
    (by
      intro _ _ m' _
      obtain ⟨b',hb'⟩ := archCoverPower_scaled C dm m'
      exact ⟨b',hb' R⟩) hc he hp
  simp_rw [hk] at hM
  exact ⟨Y,_,_,hY,I,P,hP,hM⟩

end IsPowerSectionFamily
end Langlands.KazhdanPatterson.KPArchRadial
