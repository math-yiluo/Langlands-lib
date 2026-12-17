import Langlands.Covering.KazhdanPatterson.KPTraceSourceCharacters

/-! # Existence of matched convolution powers at infinity -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global KTheory NumberField IsDedekindDomain
open Automorphic ArchimedeanGL
open scoped Classical
attribute [local instance] trivialCoefficientAction

/-- A spherical cuspidal source and compatible central characters admit
matched families at infinity, with a nonzero action on the source. -/
def KPTraceArchPowersStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r : ℕ), 0 < r →
  ∀ (c : ℤ) (C : KPTraceCoverData hζ (r+1) c) (S : KPLinearIndex K r),
    IsCuspidalRealizationSphericalAtInfinity S.val →
  let D := C.datum
  let L := fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
  let B := fun w => (D.localCocycle w).Extension
  letI := C.topology
  letI := C.group
  ∀ (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Subgroup.center D.cocycle.Extension →* ℂˣ),
    S.val.HasCentralCharacter χ →
    IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω →
  ∀ (ξ : ∀ w, Subgroup.center (L w) →* ℂˣ) (η : ∀ w, Subgroup.center (B w) →* ℂˣ),
    C.PlaceCharacters χ Ω ξ η →
  ∀ [∀ w, MeasurableSpace (Subgroup.center (L w))] [∀ w, BorelSpace (Subgroup.center (L w))]
    [∀ w, MeasurableSpace (Subgroup.center (B w))] [∀ w, BorelSpace (Subgroup.center (B w))]
    (m : ∀ w, Measure (Subgroup.center (L w))) (p : ∀ w, Measure (Subgroup.center (B w)))
    [∀ w, (m w).IsHaarMeasure] [∀ w, (p w).IsHaarMeasure]
    [Fintype ↥(kpArchimedeanPlaces K)] [∀ w, MeasurableSpace (B w)] [∀ w, BorelSpace (B w)]
    [MeasurableSpace (∀ i : ↥(kpArchimedeanPlaces K), B i.val)]
    [BorelSpace (∀ i : ↥(kpArchimedeanPlaces K), B i.val)],
  ∃ (μ : ∀ w, Measure (B w)) (β : Measure (∀ i : ↥(kpArchimedeanPlaces K), B i.val))
    (g : ℕ → SmoothCompactKernel K (r+1)) (f : ℕ → ∀ w, L w → ℂ) (U : ℕ → ∀ w, B w → ℂ) (a b : ℝ),
    (∀ w, (μ w).IsHaarMeasure) ∧ β.IsHaarMeasure ∧ C.MatchedPowers S β m p ξ η μ g f U a b

end Langlands.KazhdanPatterson
