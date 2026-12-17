import Langlands.Covering.KazhdanPatterson.KPFixedCentreMatchingTensor
import Langlands.Covering.KazhdanPatterson.KPFixedCentrePowerTraces

/-! # Tensor tests for prescribed local functions on regular powers -/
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
variable (matchKind : InfiniteMatchKind)
set_option maxRecDepth 7000
open NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity Automorphic
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
section Local
variable (v : HeightOneSpectrum (𝓞 K))
set_option quotPrecheck false
local notation "F" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "G" => GeneralLinear (r+1) F
local notation "D" => C.datum
local notation "B" => ((D).localCocycle (.inl v)).Extension
local notation "T" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "j" => WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs v
local notation "κ" => WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ
local notation "H" => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "εᵥ" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "W" => (T).Extension
local notation "hn" => kpFinitePlace_natCast_ne_zero (n := n) v

/-- Identify the two compact factors in local coordinates and give the traces
of those factors in terms of the specified test on the twisted extension. -/
def RealizesPowerTraces (S : LocalSplitData (projection T)) (l' : G → ℂ) (y' : B → ℂ) :
    letI := S.topology
    haveI := S.isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F (r+1)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
    haveI := S.t2Space
    haveI := S.locallyCompactSpace
    haveI := S.totallyDisconnectedSpace
    letI : MeasurableSpace G := borel _
    haveI : BorelSpace G := ⟨rfl⟩
    letI : MeasurableSpace W := borel _
    haveI : BorelSpace W := ⟨rfl⟩
    ∀ (μ : Measure G) (ν : Measure W) [μ.IsHaarMeasure] [ν.IsHaarMeasure]
      (_ _ : ℂ) (_ : SchwartzBruhat W), Prop := by
  let := S.topology
  have := S.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (r+1)
  have := S.t2Space
  have := S.locallyCompactSpace
  have := S.totallyDisconnectedSpace
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace W := borel _
  have : BorelSpace W := ⟨rfl⟩
  intro μ ν _ _ a b u
  exact ∃ (l : SchwartzBruhat G) (y : SchwartzBruhat W), l' = (l : G → ℂ) ∧ y' = (y : W → ℂ) ∘ j ∧
    (∀ {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ W V) (hρ : IsAdmissible ρ),
      (∀ t x, ρ (inl T t) x = ((εᵥ).val t : ℂ) • x) →
      Character.distribution ν ρ hρ y = b * Character.distribution ν ρ hρ u) ∧
    ∀ {V U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup U] [Module ℂ U]
      (ρ : Representation ℂ W V) (π : Representation ℂ G U) (hρ : IsAdmissible ρ) (hπ : IsAdmissible π),
      IsKPCharacterLift hn κ H c S εᵥ ρ π →
      Character.distribution μ π hπ l = a * Character.distribution ν ρ hρ u

end Local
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
local notation "j" => fun v => WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs v

private local instance (v : Global.FinitePlace K) :
    MeasurableSpace (Subgroup.center (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion)) :=
  inferInstanceAs (MeasurableSpace (Subgroup.center ((L) (.inl v))))

/-- Fix both trace multipliers at every finite place simultaneously, then
realize any selection of regular power tests sharing an elliptic place. -/
theorem HasOutsideUnits.exists_powerTensorOfKind {Y : Finset P}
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
    ∀ (μ : ∀ v : P, Measure ((G) v)) (ν : ∀ v : P, Measure ((W) v))
      [∀ v, (μ v).IsHaarMeasure] [∀ v, (ν v).IsHaarMeasure],
    ∃ a b : P → ℂ, (∀ v, a v ≠ 0 ∧ b v ≠ 0) ∧
    ∀ (fArch : ∀ w : V, (L) w → ℂ) (uArch : ∀ w : V, B w → ℂ),
      (∀ v : NumberField.InfinitePlace K, C.LocalTest (.inr v) (fArch (.inr v)) (uArch (.inr v))) →
      C.MatchesAtInfinity matchKind ((fc) fArch) ((uc) uArch) →
    ∀ t : ∀ v : Y, SchwartzBruhat ((W) v.val),
      (∀ v, Function.support (t v) ⊆ kpRegularPowerLocus ((T) v.val)) →
      (∃ v, Function.support (t v) ⊆ kpEllipticPowerLocus ((T) v.val)) →
    ∃ (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, B w → ℂ), C.HasMatchingTensor m p χ Ω Y f u matchKind ∧
      (∀ v, f (.inr v) = fArch (.inr v) ∧ u (.inr v) = uArch (.inr v)) ∧
      (∀ v ∉ Y, f (.inl v) = (l₀) (.inl v) ∧ u (.inl v) = u₀ (.inl v)) ∧
      ∀ v : Y, C.RealizesPowerTraces v.val (S v.val) (f (.inl v.val)) (u (.inl v.val))
        (μ v.val) (ν v.val) (a v.val) (b v.val) (t v) := by
  let : ∀ v : P, TopologicalSpace ((W) v) := fun v => (S v).topology
  let : ∀ v : P, MeasurableSpace ((G) v) := fun _ => borel _
  let : ∀ v : P, MeasurableSpace ((W) v) := fun _ => borel _
  intro μ ν hμ hν
  let : ∀ v : P, Fintype (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion) :=
    fun _ => Fintype.ofFinite _
  have hsel (v : P) : ∃ a b : ℂ, a ≠ 0 ∧ b ≠ 0 ∧
      C.HasPowerTraceFactors v (m (.inl v)) (p (.inl v)) (S v) (μ v) (ν v) a b χ Ω := by
    let : MeasurableSpace (Subgroup.center ((G) v)) :=
      inferInstanceAs (MeasurableSpace (Subgroup.center ((L) (.inl v))))
    have : BorelSpace (Subgroup.center ((G) v)) :=
      inferInstanceAs (BorelSpace (Subgroup.center ((L) (.inl v))))
    let m₀ : Measure (Subgroup.center ((G) v)) := m (.inl v)
    have : m₀.IsHaarMeasure := inferInstanceAs (m (.inl v)).IsHaarMeasure
    obtain ⟨a,b,ha,hb,hab⟩ := C.exists_powerTraceFactors v m₀ (p (.inl v)) (S v) (μ v) (ν v)
    exact ⟨a,b,ha,hb,hab χ Ω hΩ hχ⟩
  choose a b hab using hsel
  refine ⟨a,b,fun v => ⟨(hab v).1,(hab v).2.1⟩,?_⟩
  intro fArch uArch hinf hm t ht he
  choose l y hy using (fun v : Y => (hab v.val).2.2 (t v) (ht v))
  let f : ∀ w : V, (L) w → ℂ := fun w => match w with
    | .inl v => if hv : v ∈ Y then l ⟨v,hv⟩ else (l₀) (.inl v)
    | .inr v => fArch (.inr v)
  let u : ∀ w : V, B w → ℂ := fun w => match w with
    | .inl v => if hv : v ∈ Y then (y ⟨v,hv⟩ : (W) v → ℂ) ∘ (j) v else u₀ (.inl v)
    | .inr v => uArch (.inr v)
  have hfin (v : Y) : f (.inl v.val) = l v ∧ u (.inl v.val) = (y v : (W) v.val → ℂ) ∘ (j) v.val :=
    ⟨dite_eq_left v.property,dite_eq_left v.property⟩
  have hout (v : P) (hv : v ∉ Y) : f (.inl v) = (l₀) (.inl v) ∧ u (.inl v) = u₀ (.inl v) :=
    ⟨dite_eq_right hv,dite_eq_right hv⟩
  refine ⟨f,u,?_,fun _ => ⟨rfl,rfl⟩,hout,fun v => ⟨l v,y v,(hfin v).1,(hfin v).2,
    (hy v).2.2.2.2.2⟩⟩
  refine h.matchingTensorOfKind matchKind C (f := f) (u := u) ho hr hinf ?_ ?_ ?_ hout
  · exact MatchesAtInfinity.congr C hm (fun _ => ⟨rfl,rfl⟩)
  · intro v hv
    let i : Y := ⟨v,hv⟩
    unfold kpTensorCentralAverages
    rw [(hfin i).1,(hfin i).2]
    exact ⟨(hy i).1,(hy i).2.1,(hy i).2.2.1,(hy i).2.2.2.1⟩
  · obtain ⟨v,hv⟩ := he
    refine ⟨v.val,v.property,?_⟩
    unfold kpTensorCentralAverages
    rw [(hfin v).1,(hfin v).2]
    exact (hy v).2.2.2.2.1 hv

end KPTraceCoverData

namespace KPTraceCoverData
/-- Specialization to pointwise matching at infinity. -/
theorem HasOutsideUnits.exists_powerTensor :
    type_of% (@HasOutsideUnits.exists_powerTensorOfKind .pointwise) :=
  @HasOutsideUnits.exists_powerTensorOfKind .pointwise
end KPTraceCoverData
end Langlands.KazhdanPatterson
