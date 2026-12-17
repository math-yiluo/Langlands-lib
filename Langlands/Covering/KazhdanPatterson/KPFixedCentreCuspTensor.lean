import Langlands.Covering.KazhdanPatterson.KPFixedCentreCuspPower

/-! # Tensors retaining supercusp factors and local character identities -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option Elab.async false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory GeneralLinear HarmonicAnalysis HarmonicAnalysis.Distribution
open NormalizedTwoCocycle.Extension (inl projection)
open JacquetLanglands BaseChange KTheory Global
open scoped NNReal Classical

namespace KPTraceCoverData
set_option maxRecDepth 7000
open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity Automorphic
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
set_option quotPrecheck false
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open scoped NNReal
local notation "ω" => fun χ => kpTraceLinearCharacter (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom

local notation "χ'" => fun χ => kpTraceLinearRestriction (Nat.succ_ne_zero r) ((ω) χ)
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i

open JacquetLanglands BaseChange
local notation "P" => Global.FinitePlace K
variable [∀ w : KTheory.NumberFieldPlace K,
    MeasurableSpace (Subgroup.center (GeneralLinear (r+1) (KTheory.placeCompletion K w)))]
  [∀ w : KTheory.NumberFieldPlace K, MeasurableSpace (Subgroup.center (C.datum.localCocycle w).Extension)]
  {m : ∀ w, Measure (Subgroup.center (GeneralLinear (r+1) (KTheory.placeCompletion K w)))}
  {p : ∀ w, Measure (Subgroup.center (C.datum.localCocycle w).Extension)}
  {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ}
local notation "fc" => kpTensorCentralAverages m ((χ') χ)
local notation "uc" => kpTensorCentralAverages p (kpTraceCoverRestriction D Ω)
local notation "l₀" => fun w : V => kpTraceLinearTailUnit (r := r+1) w
local notation "u₀" => kpTraceTailUnit D C.ε.val
local notation "Compat" => IsKPCompatibleCentralCharacter hζ c C.hc C.ρ C.hJ C.s C.hs C.rationalLift C.ε.val

local notation "G" => fun v => GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion
local notation "T" => fun v => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "W" => fun v => NormalizedTwoCocycle.Extension ((T) v)

private local instance (v : Global.FinitePlace K) :
    MeasurableSpace (Subgroup.center (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion)) :=
  inferInstanceAs (MeasurableSpace (Subgroup.center ((L) (.inl v))))

/-- Regular power tests with one elliptic factor and two independently
specified vanishing conditions. Their three witnesses may coincide. -/
def IsCuspPowerTuple (Y : Finset P) (S : ∀ v : P, LocalSplitData (projection ((T) v))) :
    letI : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
    (∀ v : Y, SchwartzBruhat ((W) v.val)) → Prop :=
  letI : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
  letI : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
  fun t => (∀ v : Y, Function.support (t v) ⊆ kpRegularPowerLocus ((T) v.val)) ∧
    (∃ v : Y, Function.support (t v) ⊆ kpEllipticPowerLocus ((T) v.val)) ∧
    (∃ v : Y, C.CuspidalStarPullback v.val (t v : (W) v.val → ℂ)) ∧
    (∃ v : Y, IsCoverSupercuspForm ((T) v.val) (t v : (W) v.val → ℂ))

/-- The ordinary group measures and both trace multipliers are fixed
before choosing the tuple or the archimedean test functions. -/
theorem HasOutsideUnits.exists_cuspPowerTensor {Y : Finset P}
    (h : C.HasOutsideUnits Y ((fc) l₀) ((uc) u₀))
    (ho : KPSphericalOrbitalTransferStatement) (hr : 2 ≤ r+1)
    (hχ : ∀ t : ℝ≥0ˣ, centralIdeleCharacter K χ (PositiveRealIdeles.full K t) = 1)
    (hΩ : Compat χ Ω)
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w : V, BorelSpace (Subgroup.center (B w))]
    [∀ w, (m w).IsHaarMeasure] [∀ w, (p w).IsHaarMeasure]
    (S : ∀ v : P, LocalSplitData (projection ((T) v))) :
    letI : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
    letI : ∀ v : P, MeasurableSpace ((G) v) := fun _ => borel _
    letI : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
    ∀ (ν : ∀ v : P, Measure ((W) v)) [∀ v, (ν v).IsHaarMeasure],
    ∃ (μ : ∀ v : P, Measure ((G) v)) (hμ : ∀ v, (μ v).IsHaarMeasure) (a b : P → ℂ),
    letI := hμ
    (∀ v, a v ≠ 0 ∧ b v ≠ 0) ∧
    ∀ (fArch : ∀ w : V, (L) w → ℂ) (uArch : ∀ w : V, B w → ℂ),
      (∀ v : NumberField.InfinitePlace K, C.LocalTest (.inr v) (fArch (.inr v)) (uArch (.inr v))) →
      C.MatchesAtInfinity .orbital ((fc) fArch) ((uc) uArch) →
    ∀ t : ∀ v : Y, SchwartzBruhat ((W) v.val), C.IsCuspPowerTuple Y S t →
    ∃ (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, B w → ℂ), C.HasMatchingTensor m p χ Ω Y f u .orbital ∧
      (∀ v, f (.inr v) = fArch (.inr v) ∧ u (.inr v) = uArch (.inr v)) ∧
      (∀ v ∉ Y, f (.inl v) = (l₀) (.inl v) ∧ u (.inl v) = u₀ (.inl v)) ∧
      (∃ v, kpTraceLinearAt f v) ∧
      (∃ v, C.HasCoverCuspFactor v (S v) (u (.inl v))) ∧
      ∀ v : Y, C.RealizesPowerTraces v.val (S v.val) (f (.inl v.val)) (u (.inl v.val))
        (μ v.val) (ν v.val) (a v.val) (b v.val) (t v) := by
  let : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
  let : ∀ v : P, MeasurableSpace ((G) v) := fun _ => borel _
  let : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
  intro ν hν
  have hsel := fun v : P =>
    letI : BorelSpace (Subgroup.center ((G) v)) :=
      inferInstanceAs (BorelSpace (Subgroup.center ((L) (.inl v))))
    let m₀ : Measure (Subgroup.center ((G) v)) := m (.inl v)
    haveI : m₀.IsHaarMeasure := inferInstanceAs (m (.inl v)).IsHaarMeasure
    C.exists_cuspPowerFactors v m₀ (p (.inl v)) (S v) (ν v)
  choose μ hμ a b hab using hsel
  refine ⟨μ,hμ,a,b,fun v => ⟨(hab v).1,(hab v).2.1⟩,?_⟩
  intro fArch uArch hinf hm t ht
  obtain ⟨hrg,he,hf,hg⟩ := ht
  choose l y hy using (fun v : Y => (hab v.val).2.2 χ Ω hΩ hχ (t v) (hrg v))
  let f : ∀ w : V, (L) w → ℂ := fun w => match w with
    | .inl v => if hv : v ∈ Y then l ⟨v,hv⟩ else (l₀) (.inl v)
    | .inr v => fArch (.inr v)
  let u : ∀ w : V, B w → ℂ := fun w => match w with
    | .inl v => if hv : v ∈ Y then y ⟨v,hv⟩ else u₀ (.inl v)
    | .inr v => uArch (.inr v)
  have hfin (v : Y) : f (.inl v.val) = l v ∧ u (.inl v.val) = y v :=
    ⟨dite_eq_left v.property,dite_eq_left v.property⟩
  have hout (v : P) (hv : v ∉ Y) : f (.inl v) = (l₀) (.inl v) ∧ u (.inl v) = u₀ (.inl v) :=
    ⟨dite_eq_right hv,dite_eq_right hv⟩
  refine ⟨f,u,?_,fun _ => ⟨rfl,rfl⟩,hout,?_,?_,?_⟩
  · refine h.matchingTensorOfKind .orbital C (f := f) (u := u) ho hr hinf ?_ ?_ ?_ hout
    · exact MatchesAtInfinity.congr C hm (fun _ => ⟨rfl,rfl⟩)
    · intro v hv
      let i : Y := ⟨v,hv⟩
      unfold kpTensorCentralAverages
      rw [(hfin i).1,(hfin i).2]
      exact (hy i).1
    · obtain ⟨v,hv⟩ := he
      refine ⟨v.val,v.property,?_⟩
      unfold kpTensorCentralAverages
      rw [(hfin v).1,(hfin v).2]
      exact (hy v).2.1 hv
  · obtain ⟨v,hv⟩ := hf
    refine ⟨v.val,?_⟩
    unfold kpTraceLinearAt
    rw [(hfin v).1]
    exact (hy v).2.2.1 hv
  · obtain ⟨v,hv⟩ := hg
    refine ⟨v.val,?_⟩
    rw [(hfin v).2]
    exact (hy v).2.2.2.1 hv
  · intro v
    rw [(hfin v).1,(hfin v).2]
    exact (hy v).2.2.2.2

end KPTraceCoverData
end Langlands.KazhdanPatterson
