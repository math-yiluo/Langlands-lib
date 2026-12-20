import Langlands.Covering.KazhdanPatterson.KPFixedCentrePrescribedTest

/-! # Tensor assembly with a single orbital supercusp place -/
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

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
private local instance (v : Global.FinitePlace K) :
    MeasurableSpace (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion) := borel _
private local instance (v : Global.FinitePlace K) :
    BorelSpace (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion) := ⟨rfl⟩
variable [∀ w, MeasurableSpace (C.datum.localCocycle w).Extension]
  {E : Global.FinitePlace K → Type} [∀ v, AddCommGroup (E v)] [∀ v, Module ℂ (E v)]

/-- The set of places of pointwise matching is `Y.erase a`. The remaining
place `a` of `Y` participates in source detection and can supply both supercusp
factors. Outside `Y` the averages are tame units. -/
def IsDetectingTensor (m : ∀ w : V, Measure (Subgroup.center ((L) w)))
    (p : ∀ w : V, Measure (Subgroup.center (B w))) (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ)
    (Ω : Subgroup.center (D).cocycle.Extension →* ℂˣ) (Y : Finset P) (a : P)
    (μᵥ : ∀ w : V, Measure (B w)) (π : ∀ v, Representation ℂ ((G) v) (E v))
    (hπ : ∀ v, IsAdmissible (π v)) (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, B w → ℂ) : Prop :=
  a ∈ Y ∧ kpTraceTensorFactors D C.ε.val f u ∧ kpTraceLinearRegularity f ∧ C.CoverRegularity μᵥ u ∧
  C.HasOutsideUnits Y (kpTensorCentralAverages m ((χ') χ) f)
    (kpTensorCentralAverages p (kpTraceCoverRestriction D Ω) u) ∧
  C.HasEllipticMatchingFactors (Y.erase a) (kpTensorCentralAverages m ((χ') χ) f)
    (kpTensorCentralAverages p (kpTraceCoverRestriction D Ω) u) .orbital ∧
  (∀ v ∉ Y, f (.inl v) = (l₀) (.inl v)) ∧
  ∃ (μ : ∀ v : P, Measure ((G) v)) (_ : ∀ v, (μ v).IsHaarMeasure)
    (l : ∀ v : Y, SchwartzBruhat ((G) v.val)), ∀ v : Y,
      f (.inl v.val) = (l v : (G) v.val → ℂ) ∧ Character.distribution (μ v.val) (π v.val) (hπ v.val) (l v) ≠ 0

/-- Assemble a detecting tensor retaining the chosen conditions on covered
central averages throughout the finite set. -/
theorem HasOutsideUnits.exists_detectingTensor_with {Y : Finset P}
    (h : C.HasOutsideUnits Y ((fc) l₀) ((uc) u₀)) (hr : 2 ≤ r+1)
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w : V, BorelSpace (Subgroup.center (B w))]
    [∀ w, (m w).IsHaarMeasure] [∀ w, (p w).IsHaarMeasure]
    (a b : P) (ha : a ∈ Y) (hb : b ∈ Y) (hab : b ≠ a)
    (π : ∀ v, Representation ℂ ((G) v) (E v)) (hπ : ∀ v, IsAdmissible (π v))
    (Q : ∀ v : P, (B (.inl v) → ℂ) → Prop)
    (hpair : ∀ v, C.HasDetectingLocalPairWith v a b χ Ω (π v) (hπ v) (Q v))
    (fArch : ∀ w : V, (L) w → ℂ) (uArch : ∀ w : V, B w → ℂ)
    (hinf : ∀ v : NumberField.InfinitePlace K, C.LocalTest (.inr v) (fArch (.inr v)) (uArch (.inr v)))
    (hm : C.MatchesAtInfinity .orbital ((fc) fArch) ((uc) uArch))
    (μᵥ : ∀ w : V, Measure (B w)) (hsm : kpTraceLinearArchSmooth fArch)
    (hconv : kpTraceArchConvolution D μᵥ C.ε.val uArch) :
    ∃ (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, B w → ℂ),
      C.IsDetectingTensor m p χ Ω Y a μᵥ π hπ f u ∧ (∀ v, f (.inr v) = fArch (.inr v)) ∧
        ∀ v ∈ Y, Q v (((uc) u) (.inl v)) := by
  have hsel := fun v : P =>
    letI : BorelSpace (Subgroup.center ((G) v)) :=
      inferInstanceAs (BorelSpace (Subgroup.center ((L) (.inl v))))
    let m₀ : Measure (Subgroup.center ((G) v)) := m (.inl v)
    haveI : m₀.IsHaarMeasure := inferInstanceAs (m (.inl v)).IsHaarMeasure
    hpair v m₀ (p (.inl v))
  choose μ hμ l y hq using hsel
  have hy (v : P) := (hq v).2
  let f : ∀ w : V, (L) w → ℂ := fun w => match w with
    | .inl v => if v ∈ Y then (l v : (G) v → ℂ) else (l₀) (.inl v)
    | .inr v => fArch (.inr v)
  let u : ∀ w : V, B w → ℂ := fun w => match w with
    | .inl v => if v ∈ Y then y v else u₀ (.inl v)
    | .inr v => uArch (.inr v)
  have hi (v : P) (hv : v ∈ Y) : f (.inl v) = (l v : (G) v → ℂ) ∧ u (.inl v) = y v :=
    ⟨ite_eq_left hv,ite_eq_left hv⟩
  have ht (v : P) (hv : v ∉ Y) : f (.inl v) = (l₀) (.inl v) ∧ u (.inl v) = u₀ (.inl v) :=
    ⟨ite_eq_right hv,ite_eq_right hv⟩
  have hout : C.HasOutsideUnits Y ((fc) f) ((uc) u) := by
    intro v
    unfold kpTensorCentralAverages
    rw [(ht _ v.property).1,(ht _ v.property).2]
    exact h v
  have hlc (v : P) : IsLocallyConstant (f (.inl v)) ∧ IsLocallyConstant (u (.inl v)) := by
    by_cases hv : v ∈ Y
    · rw [(hi v hv).1,(hi v hv).2]
      exact ⟨(l v).property.1,(hy v).2.2.1⟩
    rw [(ht v hv).1,(ht v hv).2]
    exact ⟨(kpTraceLinearTailUnit_test v).1,(C.tameUnit_test v (h ⟨v,hv⟩).choose).1⟩
  obtain ⟨horb,hlin,S,hcov⟩ := (hy a).2.2.2.1 rfl
  refine ⟨f,u,⟨ha,C.tensorFactors_of_tail f u ?_ ?_,⟨hsm,fun v => (hlc v).1,a,?_⟩,
    ⟨fun v => (hlc v).2,hconv,a,S,?_⟩,hout,⟨⟨⟨?_,?_⟩,?_⟩,b,Finset.mem_erase.mpr ⟨hab,hb⟩,?_⟩,
    fun v hv => (ht v hv).1,μ,hμ,fun v => l v.val,fun v => ⟨(hi _ v.property).1,(hy v.val).1⟩⟩,fun _ => rfl,?_⟩
  · rintro (v|v)
    · by_cases hv : v ∈ Y
      · rw [(hi v hv).1,(hi v hv).2]
        exact (hy v).2.1
      rw [(ht v hv).1,(ht v hv).2]
      simpa only [one_smul] using C.localTest_smul (.inl v) (h ⟨v,hv⟩).choose 1 1
    exact hinf v
  · have hfin : (Sum.inl '' (Y : Set P) ∪ Set.range Sum.inr : Set V).Finite :=
      (Y.finite_toSet.image _).union (Set.finite_range _)
    filter_upwards [hfin.compl_mem_cofinite] with w hw
    cases w with
    | inr v => exact (hw (Or.inr ⟨v,rfl⟩)).elim
    | inl v => exact ht v (fun hv => hw (Or.inl ⟨v,hv,rfl⟩))
  · unfold kpTraceLinearAt
    rw [(hi a ha).1]
    exact hlin
  · rw [(hi a ha).2]
    exact hcov
  · intro v hv
    obtain ⟨hva,hv⟩ := Finset.mem_erase.mp hv
    dsimp only [kpTensorCentralAverages]
    rw [(hi v hv).1,(hi v hv).2]
    exact (hy v).2.2.2.2.1 hva
  · intro v hv
    by_cases hva : v = a
    · subst v
      dsimp only [kpTensorCentralAverages]
      rw [(hi a ha).1,(hi a ha).2]
      exact horb
    exact IsTameUnitPair.finiteMatch C v (hout ⟨v,fun h => hv (Finset.mem_erase.mpr ⟨hva,h⟩)⟩)
      kpSphericalOrbitalTransfer hr
  · exact MatchesAtInfinity.congr C hm (fun _ => ⟨rfl,rfl⟩)
  · unfold kpTensorCentralAverages
    rw [(hi b hb).1,(hi b hb).2]
    exact (hy b).2.2.2.2.2 rfl

  · intro v hv
    unfold kpTensorCentralAverages
    rw [(hi v hv).2]
    exact (hq v).1

/-- Insert the two types of finite matched pairs into the same restricted
tensor. The full set `Y` may contain arbitrarily many additional places. -/
theorem HasOutsideUnits.exists_detectingTensor {Y : Finset P}
    (h : C.HasOutsideUnits Y ((fc) l₀) ((uc) u₀)) (hr : 2 ≤ r+1)
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w : V, BorelSpace (Subgroup.center (B w))]
    [∀ w, (m w).IsHaarMeasure] [∀ w, (p w).IsHaarMeasure]
    (a b : P) (ha : a ∈ Y) (hb : b ∈ Y) (hab : b ≠ a)
    (π : ∀ v, Representation ℂ ((G) v) (E v)) (hπ : ∀ v, IsAdmissible (π v))
    (hpair : ∀ v, C.HasDetectingLocalPair v a b χ Ω (π v) (hπ v))
    (fArch : ∀ w : V, (L) w → ℂ) (uArch : ∀ w : V, B w → ℂ)
    (hinf : ∀ v : NumberField.InfinitePlace K, C.LocalTest (.inr v) (fArch (.inr v)) (uArch (.inr v)))
    (hm : C.MatchesAtInfinity .orbital ((fc) fArch) ((uc) uArch))
    (μᵥ : ∀ w : V, Measure (B w)) (hsm : kpTraceLinearArchSmooth fArch)
    (hconv : kpTraceArchConvolution D μᵥ C.ε.val uArch) :
    ∃ (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, B w → ℂ),
      C.IsDetectingTensor m p χ Ω Y a μᵥ π hπ f u ∧ (∀ v, f (.inr v) = fArch (.inr v)) := by
  obtain ⟨f,u,ht,hf,_⟩ := h.exists_detectingTensor_with C hr a b ha hb hab π hπ
    (fun _ _ => True) (fun v => HasDetectingLocalPair.with_condition C v (hpair v) (fun _ => trivial))
    fArch uArch hinf hm μᵥ hsm hconv
  exact ⟨f,u,ht,hf⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
