import Langlands.Covering.KazhdanPatterson.KPTraceTensorRealization

/-! # Matching the central averages of the adelic tests -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 280000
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
local notation "O" => kpNumberFieldIntegralRings (K := K)
local notation "I" => fun w => GeneralLinearGroup.integralSubgroup (Fin (r+1)) (O w)
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
local notation "P" => fun w => projection ((D).localCocycle w)
open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
set_option maxRecDepth 3500
local notation "Z" => Subgroup.center (D).cocycle.Extension
local notation "j" => WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs
local notation "Ωᵥ" => kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open scoped NNReal
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "ω" => fun χ => kpTraceLinearCharacter (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom

/-- Regularity before averaging together with matching after averaging. -/
def MatchedCentralAverages [MeasurableSpace (Subgroup.center H)] [MeasurableSpace (Subgroup.center M)]
    (ν : Measure (Subgroup.center H)) (ρ : Measure (Subgroup.center M))
    (φ : Subgroup.center H →* ℂˣ) (ψ : Subgroup.center M →* ℂˣ) (F : H → ℂ) (U : M → ℂ) : Prop :=
  letI := C.topology
  letI := (D).adelicTopology
  Continuous F ∧ HasCompactSupport F ∧ Continuous U ∧ HasCompactSupport U ∧
  kpTraceAntiGenuine ((q).comp (inl (D).cocycle)) C.ε U ∧
  kpTraceMatchedTests C (Nat.succ_ne_zero r) (centerAverage ν φ F) (centerAverage ρ ψ U)

theorem RealizesTensor.averages [MeasurableSpace (Subgroup.center H)] [MeasurableSpace (Subgroup.center M)]
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {α : Measure ℝ≥0ˣ} {ν : Measure (Subgroup.center H)} {ρ : Measure (Subgroup.center M)}
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {b t : ℂ} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ} {ψ : Subgroup.center M →* ℂˣ}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    (h : C.RealizesTensor α ν ρ m p b t χ Ω ψ ξ η) : C.TensorAverages m p ξ η := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  intro f u ht
  exact ⟨_,_,(h.2.2.2.2.2 f u ht).2.2.2.2.2⟩

/-- The actual adelic tests have the required regularity, and their full
central averages match, given the local conditions on the selected set. -/
theorem RealizesTensor.matched [MeasurableSpace (Subgroup.center H)] [MeasurableSpace (Subgroup.center M)]
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {α : Measure ℝ≥0ˣ} {ν : Measure (Subgroup.center H)} {ρ : Measure (Subgroup.center M)}
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {b t : ℂ} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ} {ψ : Subgroup.center M →* ℂˣ}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    (h : C.RealizesTensor α ν ρ m p b t χ Ω ψ ξ η)
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w, (m w).IsHaarMeasure]
    (hu : C.kpTraceTameUnitTransfer) {S : Finset V}
    {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (ht : C.TameOutside m p ξ η S f u) (hs : ∀ w ∈ S, C.LocalTest w (f w) (u w)) :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    ∀ [∀ w : V, BorelSpace (Subgroup.center (B w))] [∀ w, (p w).IsHaarMeasure],
    let a := fun w => centerAverage (m w) (ξ w) (f w)
    let g := fun w => centerAverage (p w) (η w) (u w)
    (∀ v, Sum.inl v ∈ S → kpTraceFiniteMatch C v (a (.inl v)) (g (.inl v))) →
    kpTraceInfiniteMatch C a g →
    (∃ v : HeightOneSpectrum (𝓞 K), kpTraceExceptionalZero
      (F := (NumberField.HeightOneSpectrum.adicAbv K v).Completion) K n (a (.inl v))) →
    let F := kpTraceAdelicLinearTest (Nat.succ_ne_zero r) n α b f
    let U := kpTraceAdelicCoverTest D C.levels C.proj (Nat.succ_ne_zero r)
      (fun a => Subtype.ext a.property) α t u
    C.MatchedCentralAverages ν ρ ((ω) χ) ψ F U := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  intro _ _ a g hfin hinf hzero
  have hw : kpTraceTensorFactors D C.ε.val f u := ht.assemble C (h.averages C) hs
  obtain ⟨hc,_,_,hξ,hη,hr⟩ := h
  obtain ⟨hf,hfc,hu',huc,hε,hpair⟩ := hr f u hw
  exact ⟨hf,hfc,hu',huc,hε,ht.matched C hu χ Ω hc hξ hη hpair hfin hinf hzero⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
