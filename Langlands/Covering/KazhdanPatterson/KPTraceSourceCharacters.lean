import Langlands.Covering.KazhdanPatterson.KPTracePowerApplication
import Langlands.Covering.KazhdanPatterson.KPTraceCompatibleCentre

/-! # Local characters for the spectral comparison at every place -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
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
set_option maxRecDepth 3500
local notation "Z" => Subgroup.center (D).cocycle.Extension
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open scoped NNReal
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "d" => kpTraceCoverSplit D C.levels C.proj (Nat.succ_ne_zero r)
  (fun a => Subtype.ext a.property)
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n (r+1)
local notation "e" => ContinuousMulEquiv.symm (kpTraceNormSplit (K := K) (Nat.succ_ne_zero r))
local notation "χₗ" => restriction (MulEquiv.toMonoidHom (ContinuousMulEquiv.toMulEquiv Q)) (linear_centre Q) e
local notation "ηₗ" => restriction (D).coverMap (D).coverMap_mem_center_iff d
local notation "ω" => fun χ => kpTraceLinearCharacter (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom
local notation "Compat" => IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val

/-- The two families of characters used for central averaging are precisely
those obtained by restriction to a single place, including at infinity. -/
def PlaceCharacters (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ)
    (ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ) (η : ∀ w : V, Subgroup.center (B w) →* ℂˣ) : Prop :=
  (∀ (w : V) a, ξ w (scalarCenterContinuousEquiv (Nat.succ_pos r) a) =
    centralIdeleCharacter K χ (kpPlaceIdeleInclusion w a)) ∧
  ∀ (w : V) z, η w z = Ω (single (D).coverMap (D).coverMap_mem_center_iff w z)

/-- Keep the character restrictions when constructing the tensor realization. -/
theorem exists_placeTensor [MeasurableSpace (Subgroup.center H)] [MeasurableSpace (Subgroup.center M)]
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    [BorelSpace (Subgroup.center H)] [∀ w : V, BorelSpace (Subgroup.center ((L) w))]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] [α.IsMulRightInvariant]
    (ν : Measure (Subgroup.center H)) [ν.IsHaarMeasure] (ρ : Measure (Subgroup.center M)) :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    ∀ [BorelSpace (Subgroup.center M)] [ρ.IsHaarMeasure] [∀ w : V, BorelSpace (Subgroup.center (B w))],
    ∃ (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (p : ∀ w : V, Measure (Subgroup.center (B w)))
      (b t : ℂ), (∀ w, (m w).IsHaarMeasure) ∧ (∀ w, (p w).IsHaarMeasure) ∧ b ≠ 0 ∧ t ≠ 0 ∧
      ∀ (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ), Compat χ Ω →
        (∀ x : ℝ≥0ˣ, centralIdeleCharacter K χ (PositiveRealIdeles.full K x) = 1) →
        ∃ ψ ξ η, C.PlaceCharacters χ Ω ξ η ∧ C.RealizesTensor α ν ρ m p b t χ Ω ψ ξ η := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  intro _ _ _
  obtain ⟨hl,hl',hl'',hb,hb',hb'',hg,hg',hg'',hh,he,he',he'',hq,hq',hq''⟩ :=
    C.tensorTopology (Nat.succ_ne_zero r)
  obtain ⟨m,p,b,t,hm,hp,hb₀,ht₀,h⟩ := exists_kpTraceAdelicTensor D C.levels C.proj
    (Nat.succ_ne_zero r) (fun a => Subtype.ext a.property) α ν ρ
  refine ⟨m,p,b,t,hm,hp,hb₀,ht₀,?_⟩
  intro χ Ω hc hχ
  obtain ⟨ψ,hψ,hΩ,hε,hη⟩ := C.exists_kpTrace_quotient_character χ Ω hc
  have hξ := kpTrace_linear_restriction n (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom hχ
  refine ⟨ψ,χₗ ((ω) χ),ηₗ ψ,⟨hξ,fun _ _ => hΩ _⟩,hc,hψ,hΩ,fun v => hξ (.inl v),hη,?_⟩
  rintro f u ⟨hf,hfc,ht,hu,huc,huk,hs⟩
  exact h ((ω) χ) ψ C.ε (kpTraceLinearCharacter_continuous (Nat.succ_pos r)
    (centralIdeleCharacter K χ).continuous) hψ hε f u hf hfc ht hu huc huk hs

variable [CompactSpace (AdeleQuotient K)] {S₀ : Finset (Global.FinitePlace K)}
  {U₀ : S₀ → Type} [∀ v, AddCommGroup (U₀ v)] [∀ v, Module ℂ (U₀ v)]
local notation "F" => fun v : S₀ => (HeightOneSpectrum.adicAbv K v.1).Completion
local notation "G" => fun v : S₀ => GeneralLinear (r+1) ((F) v)

/-- Sphericity and the torsion conditions on the selected characters
supply the compatible global pair for the comparison. -/
theorem exists_sourceCharacters (S : KPLinearIndex K r)
    (hinf : IsCuspidalRealizationSphericalAtInfinity S.val)
    (hs : ∀ v ∉ S₀, ∃ φ : S.val.realization.Space, φ ≠ 0 ∧
      ∀ k ∈ FiniteAdelicGL.localIntegral K (r+1) v, S.val.realization.localRepresentation v k φ = φ)
    (e₀ : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (τ : ∀ v, Representation ℂ ((G) v) (U₀ v)) (ω₀ : ∀ v, ((F) v)ˣ →* ℂˣ)
    (hcomp : TraceComponents S e₀ τ ω₀)
    (htors : ∀ v (z : rootsOfUnity n ((F) v)), ω₀ v z.val = 1) :
    letI := C.topology
    ∃ (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ),
      S.val.HasCentralCharacter χ ∧ Compat χ Ω := by
  let := C.topology
  let := C.group
  obtain ⟨χ,Ω,hχ,_,hu,hc,ht,hε,hΓ,hp⟩ := WeilHilbertSymbol.exists_trace_central_characters
    hζ c C.hc C.ρ C.hJ C.s C.hs C.hcoeff C.hTor C.levels C.proj C.ε.val S.val S.property hinf S₀ hs
    e₀ τ ω₀ (fun v => ⟨(hcomp v).2.1,(hcomp v).2.2,htors v⟩)
  exact ⟨χ,Ω,hχ,C.kpTrace_compatible_of_power χ Ω hu hc ht hε hΓ hp⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
