import Langlands.Covering.KazhdanPatterson.KPTraceTensorRealization

/-! # Rational central characters of the two tensor tests -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open scoped Classical
attribute [local instance] trivialCoefficientAction

section General
variable {G : Type*} [Group G] [TopologicalSpace G]
local notation "Z" => Subgroup.center G

/-- The central character conditions for a test on the quotient by `Γ`. -/
def kpTraceRationalCharacter (Γ : Subgroup G) (φ : Z →* ℂˣ) : Prop :=
  Continuous φ ∧ ∀ z : Z, z.val ∈ Γ → φ z = 1

/-- Equip a compact test with a rational character and a central cutoff. -/
def kpTraceRationalCharacter.test [MeasurableSpace G] {Γ : Subgroup G} {φ : Z →* ℂˣ}
    (h : kpTraceRationalCharacter Γ φ) (μ : Measure Z) [μ.IsHaarMeasure]
    {w : Z → ℂ} (hw : kpTraceCutoff (Γ.subgroupOf Z) w) {f : G → ℂ}
    (hc : Continuous f) (hf : HasCompactSupport f) : KPTraceCentralTest Γ :=
  ⟨f,hc,hf,φ,h.1,h.2,μ,inferInstance,inferInstance,w,hw⟩

end General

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
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "d" => kpTraceCoverSplit D C.levels C.proj (Nat.succ_ne_zero r)
  (fun a => Subtype.ext a.property)
local notation "ω" => fun χ => kpTraceLinearCharacter (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "Γ" => kpSplitCentreRationalSubgroup D C.rationalLift

/-- The descended character is trivial on the central part of the rational
subgroup since a central element there lifts into the automorphic subgroup. -/
theorem RealizesTensor.rational [MeasurableSpace (Subgroup.center H)] [MeasurableSpace (Subgroup.center M)]
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {α : Measure ℝ≥0ˣ} {ν : Measure (Subgroup.center H)} {ρ : Measure (Subgroup.center M)}
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {b t : ℂ} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ} {ψ : Subgroup.center M →* ℂˣ}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    (h : C.RealizesTensor α ν ρ m p b t χ Ω ψ ξ η) :
    letI := C.topology
    letI := (D).adelicTopology
    kpTraceRationalCharacter Δ ((ω) χ) ∧ kpTraceRationalCharacter Γ ψ := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  refine ⟨⟨kpTraceLinearCharacter_continuous (Nat.succ_pos r) (centralIdeleCharacter K χ).continuous,
    kpTraceLinearCharacter_trivial (Nat.succ_pos r) (centralIdeleCharacter_principal K χ)⟩,h.2.1,?_⟩
  intro z hz
  let y := kpTraceSplitCentreEquiv d (1,z)
  have he : kpTraceCentreSnd d y = z :=
    congrArg Prod.snd ((kpTraceSplitCentreEquiv d).symm_apply_apply (1,z))
  have hq : q y.val = z.val := by
    have hy : (d y.val).2 = z.val := congrArg Subtype.val he
    rw [kpTraceCoverSplit_apply] at hy
    exact hy
  obtain ⟨x,hx,hxz⟩ := hz
  have hk : y.val * x⁻¹ ∈ kpSplitCentreLift D := by
    apply (QuotientGroup.eq_one_iff _).mp
    change q (y.val * x⁻¹) = 1
    rw [map_mul,map_inv,hq,hxz,mul_inv_cancel]
  rw [← he,h.2.2.1]
  apply h.1.2.2.2.2.1
  have hh : y.val * x⁻¹ * x ∈ kpAutomorphicSubgroup D C.rationalLift :=
    Subgroup.mul_mem _
      ((le_sup_left : kpSplitCentreLift D ≤ kpAutomorphicSubgroup D C.rationalLift) hk)
      ((le_sup_right : C.rationalLift.range ≤ kpAutomorphicSubgroup D C.rationalLift) hx)
  simpa using hh

end KPTraceCoverData
end Langlands.KazhdanPatterson
