import Langlands.Covering.KazhdanPatterson.KPTraceDoubleMatchAt
import Langlands.Covering.KazhdanPatterson.KPTraceDegreeOneMatchedPowers

/-! # From the real local comparison to matched powers at infinity -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option Elab.async false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory MeasureTheory.Measure Global KTheory NumberField IsDedekindDomain
open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic TraceFormula ArchimedeanGL
open KPArchRadial
open scoped Classical Matrix.Norms.Operator
attribute [local instance] trivialCoefficientAction

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {r : ℕ}
  {hζ : (primitiveRoots 2 K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "V" => KTheory.NumberFieldPlace K
local notation "I" => NumberField.InfinitePlace K
local notation "L" => fun i => GeneralLinear (r+1) (KTheory.placeCompletion K i)
local notation "D" => C.datum
local notation "B" => fun i => NormalizedTwoCocycle.Extension ((D).localCocycle i)
local notation "Z" => Subgroup.center (D).cocycle.Extension
local notation "G" => (GeneralLinear (r+1) ℝ)
local notation "H" => (GeneralLinear (r+1) ℂ)

/-- Local solvability for all radii and compatible place characters in degree two. -/
def AdmitsDoubleMatch (v : I) : Prop :=
  let w : V := .inr v
  letI := C.topology
  letI := C.group
  ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure]
    [MeasurableSpace (Subgroup.center ((L) w))] [BorelSpace (Subgroup.center ((L) w))]
    [MeasurableSpace (Subgroup.center ((B) w))] [BorelSpace (Subgroup.center ((B) w))]
    [MeasurableSpace ((B) w)] [BorelSpace ((B) w)]
    (m : Measure (Subgroup.center ((L) w))) (p : Measure (Subgroup.center ((B) w)))
    (σ : Measure ((B) w)) [m.IsHaarMeasure] [p.IsHaarMeasure] [σ.IsHaarMeasure]
    (ξ : Subgroup.center ((L) w) →* ℂˣ) (η : Subgroup.center ((B) w) →* ℂˣ) (R : ℝ),
    C.ArchPowerCharacters v ξ η → ∃ U, C.DoubleMatchAt v μ ν m p σ ξ η R U

theorem admitsDoubleMatch_complex {v : I} (hv : v.IsComplex) : C.AdmitsDoubleMatch v := by
  let := C.topology
  have := C.group
  intro _ _ μ _ _ _ ν _ _ _ _ _ _ _ m p σ _ _ _ ξ η R
  exact C.exists_doubleMatchAt_complex v μ ν m p σ ξ η hv R

variable [CompactSpace (AdeleQuotient K)]

theorem exists_doubleMatchedPowers_of_real (S : KPLinearIndex K r)
    (hs : IsCuspidalRealizationSphericalAtInfinity S.val)
    (hreal : ∀ v : I, v.IsReal → C.AdmitsDoubleMatch v) :
  letI := C.topology
  letI := C.group
  ∀ (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ),
    S.val.HasCentralCharacter χ →
    IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val χ Ω →
  ∀ (ξ : ∀ w, Subgroup.center ((L) w) →* ℂˣ) (η : ∀ w, Subgroup.center (B w) →* ℂˣ),
    C.PlaceCharacters χ Ω ξ η →
  ∀ [∀ w, MeasurableSpace (Subgroup.center ((L) w))] [∀ w, BorelSpace (Subgroup.center ((L) w))]
    [∀ w, MeasurableSpace (Subgroup.center (B w))] [∀ w, BorelSpace (Subgroup.center (B w))]
    (m : ∀ w, Measure (Subgroup.center ((L) w))) (p : ∀ w, Measure (Subgroup.center (B w)))
    [∀ w, (m w).IsHaarMeasure] [∀ w, (p w).IsHaarMeasure]
    [Fintype ↥(kpArchimedeanPlaces K)] [∀ w, MeasurableSpace (B w)] [∀ w, BorelSpace (B w)]
    [MeasurableSpace (∀ i : ↥(kpArchimedeanPlaces K), B i.val)]
    [BorelSpace (∀ i : ↥(kpArchimedeanPlaces K), B i.val)],
  ∃ (σ : ∀ w, Measure (B w)) (β : Measure (∀ i : ↥(kpArchimedeanPlaces K), B i.val))
    (g : ℕ → SmoothCompactKernel K (r+1)) (f : ℕ → ∀ w, (L) w → ℂ) (U : ℕ → ∀ w, B w → ℂ) (a b : ℝ),
    (∀ w, (σ w).IsHaarMeasure) ∧ β.IsHaarMeasure ∧ C.MatchedPowers S β m p ξ η σ g f U a b := by
  let := C.topology
  have := C.group
  intro χ Ω hχ hΩ ξ η hplace _ _ _ _ m p _ _ _ _ _ _ _
  obtain ⟨_,_,_,ht,ht',hl,_⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  let : MeasurableSpace G := borel _
  let : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace H := borel _
  let : BorelSpace H := ⟨rfl⟩
  let μ : Measure G := haar
  let ν : Measure H := haar
  have : μ.IsHaarMeasure := by unfold μ; infer_instance
  have : ν.IsHaarMeasure := by unfold ν; infer_instance
  let σ : ∀ w : V, Measure (B w) := fun _ => haar
  have hσ : ∀ w, (σ w).IsHaarMeasure := fun _ => by unfold σ; infer_instance
  obtain ⟨R,a,ha⟩ := exists_doubleLinearPowers μ ν S hs
  have h (v : I) : C.AdmitsDoubleMatch v := by
    by_cases hv : v.IsReal
    · exact hreal v hv
    exact C.admitsDoubleMatch_complex (InfinitePlace.not_isReal_iff_isComplex.mp hv)
  choose u hu using fun v : I => h v μ ν (m (.inr v)) (p (.inr v)) (σ (.inr v))
    (ξ (.inr v)) (η (.inr v)) (R v) (C.archPowerCharacters_of_global v S χ Ω ξ η hχ hΩ hplace)
  let f : ℕ → ∀ w : V, (L) w → ℂ := fun j => Sum.rec (motive := fun w => (L) w → ℂ)
    (fun _ _ => 0) (fun v => doubleLinearPower μ ν v (R v) j)
  let U : ℕ → ∀ w : V, (B) w → ℂ := fun j => Sum.rec (motive := fun w => (B) w → ℂ)
    (fun _ _ => 0) (fun v => u v j)
  have hi (v : I) : C.ArchCoverPowersAt v (σ (.inr v)) (fun j => U j (.inr v)) := (hu v).1
  obtain ⟨β,b,hβ,hb⟩ := C.coverPowers_of_compact U σ (fun v => (hi v).1)
  refine ⟨σ,β,doubleLinearKernel μ ν R,f,U,a,b,hσ,hβ,ha,hb,fun k => ?_⟩
  let j := 2*k+1
  refine ⟨fun v => ?_,?_,fun v => (doubleLinearPower_input μ ν v (R v) j).2.2,
    C.archConvolution_of_powers U σ hi (2*k),fun _ => rfl⟩
  · obtain ⟨hc,hs',_⟩ := doubleLinearPower_input μ ν v (R v) j
    obtain ⟨_,ht,hts,he⟩ := (hi v).2 j
    exact ⟨hc,hs',ht,hts,he⟩
  · apply kpTraceInfiniteMatch.of_even C (by decide)
    exact fun x hx v => (hu v).2 k x hx

end KPTraceCoverData

/-- The remaining local input for the general existence assertion concerns only real double covers. -/
theorem kpTraceArchPowers_of_real
    (h : ∀ (K : Type) [Field K] [NumberField K] (hζ : (primitiveRoots 2 K).Nonempty)
      (r : ℕ), 0 < r → ∀ (c : ℤ) (C : KPTraceCoverData hζ (r+1) c) (v : NumberField.InfinitePlace K),
        v.IsReal → C.AdmitsDoubleMatch v) : KPTraceArchPowersStatement := by
  intro K _ _ _ n _ hζ r hr c C S hs
  by_cases hv : ∃ v : NumberField.InfinitePlace K, v.IsReal
  · obtain ⟨v,hv⟩ := hv
    rcases eq_one_or_eq_two_of_isReal hζ hv with rfl | rfl
    · exact C.exists_degreeOneMatchedPowers S
    · exact C.exists_doubleMatchedPowers_of_real S hs (h K hζ r hr c C)
  · have : IsTotallyComplex K := ⟨fun v => InfinitePlace.not_isReal_iff_isComplex.mp
      (fun hv' => hv ⟨v,hv'⟩)⟩
    exact C.exists_complexMatchedPowers S hs

end Langlands.KazhdanPatterson
