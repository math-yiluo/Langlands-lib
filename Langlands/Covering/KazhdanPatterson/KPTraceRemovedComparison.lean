import Langlands.Covering.KazhdanPatterson.KPTraceSelectedRemoval

/-! # Operator comparison with a removable auxiliary place -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global KTheory NumberField IsDedekindDomain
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
set_option maxRecDepth 6500
local notation "Z" => Subgroup.center (D).cocycle.Extension
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open scoped NNReal
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "ω" => fun χ => kpTraceLinearCharacter (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom
open BaseChange JacquetLanglands
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "σ" => C.rationalLift
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c C.hc C.ρ C.hJ
  C.s C.hs C.hcoeff C.hTor
local notation "P" => kpSplitCentreQuotientProjection D (Nat.succ_ne_zero r)

/-- Local hypotheses on the factors and matching conditions on their central averages. -/
def MatchedTensor [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (p : ∀ w : V, Measure (Subgroup.center (B w)))
    (ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ) (η : ∀ w : V, Subgroup.center (B w) →* ℂˣ)
    (S : Finset V) (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, B w → ℂ) : Prop :=
  let a := fun w => centerAverage (m w) (ξ w) (f w)
  let g := fun w => centerAverage (p w) (η w) (u w)
  C.TameOutside m p ξ η S f u ∧ (∀ w ∈ S, C.LocalTest w (f w) (u w)) ∧
    (∀ v, Sum.inl v ∈ S → kpTraceFiniteMatch C v (a (.inl v)) (g (.inl v))) ∧
    kpTraceInfiniteMatch C a g

/-- Changing one selected finite place leaves the tail and infinite matches intact. -/
theorem MatchedTensor.update [ms : ∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [ps : ∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    {S : Finset V} {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (h : C.MatchedTensor m p ξ η S f u) {v : Global.FinitePlace K} (hv : Sum.inl v ∈ S)
    (d : C.Component v) (a b : ℝ≥0) (x : (C.tracePlace d).Test) {Q : Prop}
    (hx : @SelectedAt K _ _ n r _ hζ c C v d (ms (.inl v)) (ps (.inl v))
      (m (.inl v)) (p (.inl v)) (ξ (.inl v)) (η (.inl v)) a b Q x) :
    C.MatchedTensor m p ξ η S (Function.update f (.inl v) (C.selectedLinear d a x))
      (Function.update u (.inl v) (C.selectedCover d b x)) := by
  obtain ⟨ht,hs,hfin,hi⟩ := h
  refine ⟨?_,?_,?_,?_⟩
  · intro w hw
    have he : w ≠ .inl v := by rintro rfl; exact hw hv
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := ht w hw
    exact ⟨h₁,h₂,h₃,(Function.update_of_ne he _ _).trans h₄,(Function.update_of_ne he _ _).trans h₅⟩
  · intro w hw
    by_cases he : w = .inl v
    · subst w
      erw [Function.update_self, Function.update_self]
      exact hx.1
    erw [Function.update_of_ne he, Function.update_of_ne he]
    exact hs w hw
  · intro w hw
    dsimp only
    by_cases he : w = v
    · subst w
      erw [Function.update_self, Function.update_self]
      exact hx.2.2.2.1
    have hn : (Sum.inl w : V) ≠ .inl v := fun e => he (Sum.inl.inj e)
    erw [Function.update_of_ne hn, Function.update_of_ne hn]
    exact hfin w hw
  · intro g hg
    obtain ⟨t,ht',hmatch⟩ := hi g hg
    refine ⟨t,ht',fun w => ?_⟩
    have hn : (Sum.inr w : V) ≠ .inl v := by simp
    dsimp only
    erw [Function.update_of_ne hn, Function.update_of_ne hn]
    exact hmatch w

/-- A pair cut in twisted coordinates modifies the two products by the
required indicator functions. -/
theorem selected_update_cut {v : Global.FinitePlace K} (d : C.Component v) (a b : ℝ≥0)
    (x : (C.tracePlace d).Test) {U : Set (C.tracePlace d).Lin} (hU : (C.tracePlace d).Removal U)
    {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (hf : f (.inl v) = C.selectedLinear d a x) (hu : u (.inl v) = C.selectedCover d b x) :
    kpTraceTensorCutAt D v U f u (Function.update f (.inl v) (C.selectedLinear d a (hU.cut x)))
      (Function.update u (.inl v) (C.selectedCover d b (hU.cut x))) := by
  refine ⟨fun w hw => ⟨Function.update_of_ne hw _ _,Function.update_of_ne hw _ _⟩,?_⟩
  erw [Function.update_self, Function.update_self, hf, hu]
  exact C.selected_cut d a b x hU

/-- One finite place enforces regularity. At the auxiliary place the cut
can then be chosen so that the modified operator traces agree while all
local spectral weights of the auxiliary test stay fixed. -/
def RemovedComparisonStatement : Prop :=
  ∀ [MeasurableSpace H] [MeasurableSpace M]
    [ms : ∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [ps : ∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    (α : Measure ℝ≥0ˣ) (ν : Measure (Subgroup.center H)) (ρ : Measure (Subgroup.center M))
    (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (p : ∀ w : V, Measure (Subgroup.center (B w)))
    (b t : ℂ) (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ) (ψ : Subgroup.center M →* ℂˣ)
    (ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ) (η : ∀ w : V, Subgroup.center (B w) →* ℂˣ)
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w, (m w).IsHaarMeasure],
    C.RealizesTensor α ν ρ m p b t χ Ω ψ ξ η → C.kpTraceTameUnitTransfer →
    ∀ (S : Finset V) (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, B w → ℂ),
    C.MatchedTensor m p ξ η S f u →
    ∀ (v k : Global.FinitePlace K) (d : C.Component v) (a e : ℝ≥0) (x : (C.tracePlace d).Test),
    Sum.inl v ∈ S → (C.tracePlace d).IntegralPair x →
    f (.inl v) = C.selectedLinear d a x → u (.inl v) = C.selectedCover d e x →
    (∀ U : Set (C.tracePlace d).Lin, ∀ hU : (C.tracePlace d).Removal U,
      @SelectedAt K _ _ n r _ hζ c C v d (ms (.inl v)) (ps (.inl v))
        (m (.inl v)) (p (.inl v)) (ξ (.inl v)) (η (.inl v)) a e False (hU.cut x)) →
    (∀ g, f (.inl k) g ≠ 0 → IsRegularSemisimple (g ^ n)) →
    (∀ y, u (.inl k) y ≠ 0 → IsRegularSemisimple y.right) →
    ∀ (w : Subgroup.center H → ℂ) (z : Subgroup.center M → ℂ), C.Cutoffs w z →
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    letI := (D).adelic_isTopologicalGroup C.levels
    letI := kpTraceNormOneRational_discrete K (r+1)
    letI := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj (Nat.succ_ne_zero r)
    ∀ [∀ w : V, BorelSpace (Subgroup.center (B w))] [∀ w, (p w).IsHaarMeasure]
      [BorelSpace M] [BorelSpace H] [ν.IsHaarMeasure] [ρ.IsHaarMeasure]
      (μ : Measure M) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
      (μ₀ : Measure H) [μ₀.IsHaarMeasure] [μ₀.IsMulRightInvariant],
    μ.map P = μ₀ →
    ∃ (U : Set (C.tracePlace d).Lin) (hU : (C.tracePlace d).Removal U),
      let x' := hU.cut x
      let f' := Function.update f (.inl v) (C.selectedLinear d a x')
      let u' := Function.update u (.inl v) (C.selectedCover d e x')
      let F := kpTraceAdelicLinearTest (Nat.succ_ne_zero r) n α b f'
      let Y := kpTraceAdelicCoverTest D C.levels C.proj (Nat.succ_ne_zero r)
        (fun a => Subtype.ext a.property) α t u'
      C.MatchedTensor m p ξ η S f' u' ∧
      (∀ s : (C.tracePlace d).TwistedModel,
        (C.tracePlace d).twistedLinear s x' = (C.tracePlace d).twistedLinear s x) ∧
      (∀ i : (C.tracePlace d).Term, (C.tracePlace d).cover i x' = (C.tracePlace d).cover i x) ∧
      ∀ l y : ℂ,
      kpTraceOperatorTrace Δ μ₀ (kpTraceCutoffAverage (Subgroup.center H).subtype ((ω) χ) ν w F) l →
      kpTraceOperatorTrace Γ μ (kpTraceCutoffAverage (Subgroup.center M).subtype ψ ρ z Y) y → y = l

set_option maxHeartbeats 4200000 in
theorem removedComparison : C.RemovedComparisonStatement := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  let := kpTraceNormOneRational_discrete K (r+1)
  let := kpSplitCentreRational_discreteTopology D σ hσ C.levels C.proj (Nat.succ_ne_zero r)
  intro _ _ ms ps α ν ρ m p b t χ Ω ψ ξ η _ _ h hu S f u htest v k d a e x hv hx hf hc hsel hk hk'
    w z hw _ _ _ _ _ _ μ _ _ μ₀ _ _ hμ
  have hfac := htest.1.assemble C (h.averages C) htest.2.1
  obtain ⟨_,hF,_,hY,_⟩ := h.2.2.2.2.2 f u hfac
  obtain ⟨U,hU,hs⟩ := C.tensorRemoval v k d α b t f u hfac hk hk' hF hY
  have hnew := htest.update C hv d a e (hU.cut x) (hsel U hU)
  have hcut := C.selected_update_cut d a e x hU hf hc
  have hfac' := hnew.1.assemble C (h.averages C) hnew.2.1
  obtain ⟨hl,hy⟩ := hs _ _ hcut hfac'
  obtain ⟨hs₁,hs₂⟩ := hU.weights hx
  refine ⟨U,hU,hnew,hs₁,hs₂,?_⟩
  intro l y h₁ h₂
  exact h.comparePower C hu hnew.1 hnew.2.1 hw hμ hnew.2.2.1 hnew.2.2.2 hl hy h₁ h₂

end KPTraceCoverData
end Langlands.KazhdanPatterson
