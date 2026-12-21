import Langlands.Covering.KazhdanPatterson.KPTraceProductAssembly
import Langlands.Covering.KazhdanPatterson.KPTraceAuxiliaryTail
import Langlands.Covering.KazhdanPatterson.KPTraceCorrectedSelected

/-! # Product tests with corrected outside units -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8500000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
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
local notation "Z" => Subgroup.center (D).cocycle.Extension
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open scoped NNReal
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
open BaseChange JacquetLanglands KPArchRadial Correspondence
attribute [local instance] kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup
open scoped KPTracePlace Matrix.Norms.Operator
local notation "∞K" => NumberField.InfinitePlace K
local notation "G" => GeneralLinear (r+1) ℂ
local notation "ω" => fun χ => kpTraceLinearCharacter (Nat.succ_pos r) (centralIdeleCharacter K χ).toMonoidHom
local notation "ξ" => fun χ => kpTraceLinearRestriction (Nat.succ_ne_zero r) ((ω) χ)
local notation "η" => kpTraceCoverRestriction D
variable (S₀ : Finset (Global.FinitePlace K)) (d : ∀ v : S₀, C.Component v.val)
local notation "i" => fun v : S₀ => (Sum.inl v.val : V)
local notation "A" => fun v : S₀ => C.tracePlace (d v)
open ArchimedeanGL

local notation "W" => {v // v ∉ S₀}
local notation "place₀" => fun v : W => (Sum.inl v.val : V)
local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
local notation "Δ" => ∀ w : W, ((σ₀) w).Extension →* rootsOfUnity n (HeightOneSpectrum.adicAbv K w.val).Completion
local notation "tame" => kpNumberFieldTamePlaces (K := K) n

/-- Finite and infinite multipliers uniform in the tests and radial powers.
The ordinary and covering weights still depend on these choices. -/
def ProductScalings [IsTotallyComplex K]
    [ms : ∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [ps : ∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (p : ∀ w : V, Measure (Subgroup.center (B w)))
    (χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ) (Ω : Z →* ℂˣ)
    (Q : S₀ → Prop) (y : ∀ v : S₀, (A v).Test) (a e : S₀ → ℝ≥0) (β : ∞K → ℝ≥0) : Prop :=
  letI := C.topology
  (∀ v, 0 < a v) ∧ (∀ v, 0 < e v) ∧ (∀ w, 0 < β w) ∧
  (∀ (v : S₀) (x : (A v).Test), (Q v → x = y v) → (¬Q v → (A v).Matches x) →
    @ScaledPair K _ _ n r _ hζ c C v.val (d v) (ms (i v)) (ps (i v))
      (m (i v)) (p (i v)) ((ξ) χ (i v)) (η Ω (i v)) (a v) (e v) (Q v) x) ∧
    ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] (R : ∞K → ℝ) (j : ℕ)
      (f : ∀ w : V, (L) w → ℂ) (u : ∀ w : V, (B) w → ℂ), HasArchPowerFactors C μ R (j+1) f u →
      let t := C.archScale β u
      (∀ v : ∞K, C.LocalTest (.inr v) (f (.inr v)) (t (.inr v))) ∧
      kpTraceInfiniteMatch C (fun w => centerAverage (m w) ((ξ) χ w) (f w))
        (fun w => centerAverage (p w) (η Ω w) (t w)) ∧
      kpTraceLinearArchSmooth f ∧ (∀ v : ∞K, kpTraceInputAt D C.ε.val (.inr v) (t (.inr v))) ∧
      ∀ [∀ w : V, MeasurableSpace ((B) w)] [∀ w : V, BorelSpace ((B) w)]
        (μ₀ : ∀ w : V, Measure ((B) w)) [∀ w, IsHaarMeasure (μ₀ w)], kpTraceArchConvolution D μ₀ C.ε.val t


theorem productScalings [IsTotallyComplex K]
    [MeasurableSpace (Subgroup.center H)] [MeasurableSpace (Subgroup.center M)]
    [ms : ∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [ps : ∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {α : Measure ℝ≥0ˣ} {ν : Measure (Subgroup.center H)} {ρ : Measure (Subgroup.center M)}
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {b t : ℂ} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ} {ψ : Subgroup.center M →* ℂˣ}
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w, (m w).IsHaarMeasure]
    (h : C.RealizesRestrictedTensor α ν ρ m p b t χ Ω ψ)
    (hsplit : ∀ x : ℝ≥0ˣ, centralIdeleCharacter K χ (PositiveRealIdeles.full K x) = 1)
    (Q : S₀ → Prop) (y : ∀ v : S₀, (A v).Test) (hy : ∀ v, Q v → (A v).IntegralPair (y v)) :
    letI := C.topology
    letI := C.group
    ∀ [∀ w : V, BorelSpace (Subgroup.center (B w))] [∀ w, (p w).IsHaarMeasure],
    ∃ a e β, C.ProductScalings S₀ d m p χ Ω Q y a e β := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  intro _ _
  unfold RealizesRestrictedTensor at h
  have choosePair (v : S₀) : ∃ a e : ℝ≥0, 0 < a ∧ 0 < e ∧ ∀ x : (A v).Test,
      (Q v → x = y v) → (¬Q v → (A v).Matches x) →
      @ScaledPair K _ _ n r _ hζ c C v.val (d v) (ms (i v)) (ps (i v))
        (m (i v)) (p (i v)) ((ξ) χ (i v)) (η Ω (i v)) a e (Q v) x := by
    obtain ⟨hfree,hfixed⟩ := C.realizedScales (d v) h
    by_cases hv' : Q v
    · obtain ⟨a,e,he⟩ := hfixed (y v) (hy v hv')
      refine ⟨a,e,he.1,he.2.1,fun x hx _ => ?_⟩
      rw [hx hv',eq_true hv']
      exact he
    obtain ⟨a,e,ha,he,hmatch⟩ := hfree
    refine ⟨a,e,ha,he,fun x _ hx => ?_⟩
    rw [eq_false hv']
    exact hmatch x (hx hv')
  choose a e ha he hpairs using choosePair
  obtain ⟨β,hβ,harch⟩ := C.archMatchedFactors m p
  exact ⟨a,e,β,ha,he,hβ,hpairs,harch χ Ω h.1 hsplit⟩

/-- A pair of tensors at each allowed tuple and odd index, with prescribed
units for the chosen changes of coordinates. -/
def CorrectedProductAssembly
    {Ω : Z →* ℂˣ} {T₀ : Finset (Global.FinitePlace K)} {hv : ∀ w : W, (place₀) w ∈ tame} {δ₀ : Δ}
    (hΔ : C.CorrectedPlaces Ω S₀ T₀ hv δ₀)
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (p : ∀ w : V, Measure (Subgroup.center (B w)))
    (ξ₀ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ) (η₀ : ∀ w : V, Subgroup.center (B w) →* ℂˣ)
    (Q : S₀ → Prop) (y : ∀ v : S₀, (A v).Test) (k : S₀) (a e : S₀ → ℝ≥0)
    (g : ℕ → SmoothCompactKernel K (r+1)) (U : ℕ → ∀ w : V, B w → ℂ) : Prop :=
  letI := C.topology
  ∀ x, KPTracePlace.ProductTests (fun v => A v) Q y k x → ∀ j : ℕ,
    ∃ (F : ∀ w : V, (L) w → ℂ) (T : ∀ w : V, B w → ℂ),
      (∀ v : S₀, F (i v) = C.selectedLinear (d v) (a v) (x v)) ∧
      (∀ v : S₀, T (i v) = C.selectedCover (d v) (e v) (x v)) ∧
      (∀ z, (g (2*j+1)).val.val z = ∏ w : ∞K,
        F (.inr w) (Matrix.GeneralLinearGroup.map (kpInfiniteAdeleEval w) z)) ∧
      (∀ w : ∞K, T (.inr w) = U (2*j+1) (.inr w)) ∧
      kpTraceTensorFactors D C.ε.val F T ∧
      hΔ.Units C m p F T ∧ C.AuxiliaryTail S₀ m p ξ₀ η₀ F T ∧
      ∀ [∀ w : V, MeasurableSpace (B w)] [∀ w : V, BorelSpace (B w)]
        (μᵥ : ∀ w : V, Measure (B w)) [∀ w, (μᵥ w).IsHaarMeasure],
        C.AuxiliaryConditions S₀ μᵥ m p ξ₀ η₀ F T


theorem ProductScalings.assemble [IsTotallyComplex K] [CompactSpace (AdeleQuotient K)]
    [MeasurableSpace (Subgroup.center H)] [MeasurableSpace (Subgroup.center M)]
    [ms : ∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {α : Measure ℝ≥0ˣ} {ν : Measure (Subgroup.center H)} {ρ : Measure (Subgroup.center M)}
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {b t : ℂ} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ} {ψ : Subgroup.center M →* ℂˣ}
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w, (m w).IsHaarMeasure]
    (h : C.RealizesRestrictedTensor α ν ρ m p b t χ Ω ψ)
    {S : CuspidalOperatorRealization K r} (hχ : S.HasCentralCharacter χ)
    (hs : ∀ v ∉ S₀, ∃ φ : S.realization.Space, φ ≠ 0 ∧
      ∀ z ∈ FiniteAdelicGL.localIntegral K (r+1) v, S.realization.localRepresentation v z φ = φ)
    (q : Bool → ↥S₀) (hq : Function.Injective q) (y : ∀ v : S₀, (A v).Test)
    {T₀ : Finset (Global.FinitePlace K)} {hv : ∀ w : W, (place₀) w ∈ tame} {δ₀ : Δ}
    (hΔ : C.CorrectedPlaces Ω S₀ T₀ hv δ₀)
    (hy : ∀ j, (A (q j)).IntegralPair (y (q j)))
    {a e : S₀ → ℝ≥0} {β : ∞K → ℝ≥0} (hsc : C.ProductScalings S₀ d m p χ Ω (Set.range q) y a e β) :
    letI := C.topology
    letI := C.group
    ∀ [∀ w : V, BorelSpace (Subgroup.center (B w))] [∀ w, (p w).IsHaarMeasure],
    ∀ [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] (R : ∞K → ℝ)
      (g : ℕ → SmoothCompactKernel K (r+1)), (∀ j z, (g j).val.val z = archLinearPower μ n R j z) →
    ∀ k : S₀, C.CorrectedProductAssembly S₀ d hΔ m p ((ξ) χ) (η Ω) (Set.range q) y k a e g
      (C.radialCoverFamily μ R β) := by
  let := C.topology
  let := C.group
  intro _ _
  unfold RealizesRestrictedTensor at h
  obtain ⟨_,_,_,hpairs,harch⟩ := hsc
  intro _ _ μ _ R g hg k x hx j
  let lf := fun v : Global.FinitePlace K => if h' : v ∈ S₀ then
    C.selectedLinear (d ⟨v,h'⟩) (a ⟨v,h'⟩) (x ⟨v,h'⟩) else
    @scaledLinearUnit K _ _ r v (ms (.inl v)) (m (.inl v))
  let lt := fun v : Global.FinitePlace K => if h' : v ∈ S₀ then
    C.selectedCover (d ⟨v,h'⟩) (e ⟨v,h'⟩) (x ⟨v,h'⟩) else
    C.correctedCoverUnit v (p (.inl v)) (hΔ.2.2 ⟨v,h'⟩).1.equiv
  obtain ⟨f,u₀,hpower,hf₀,hu₀⟩ := HasArchPowerFactors.extend C μ R (2*j+1) lf lt
  let u := C.archScale β u₀
  obtain ⟨hi,hm,hl,_,hc⟩ := harch μ R (2*j) f u₀ hpower
  have hF (v : S₀) : f (i v) = C.selectedLinear (d v) (a v) (x v) := by
    rw [hf₀]; exact dite_eq_left v.property
  have hU (v : S₀) : u (i v) = C.selectedCover (d v) (e v) (x v) := by
    change u₀ (i v) = _
    rw [hu₀]; exact dite_eq_left v.property
  have ht : hΔ.Units C m p f u := by
    intro w
    change f (.inl w.val) = _ ∧ u₀ (.inl w.val) = _
    rw [hf₀,hu₀]
    exact ⟨dite_eq_right w.property,dite_eq_right w.property⟩
  have hp := fun v => hpairs v (x v) (hx.1 v) (hx.2.1 v)
  let favg := fun w : V => centerAverage (m w) ((ξ) χ w) (f w)
  let uavg := fun w : V => centerAverage (p w) (η Ω w) (u w)
  have sel (v : S₀) : C.SelectedTest v.val (v ∈ Set.range q) False (f (i v))
      (favg (i v)) (u (i v)) (uavg (i v)) := by
    dsimp only [favg,uavg]
    rw [hF,hU]
    exact (hp v).2.2.1
  have hsub {v} (h : v ∉ T₀) : v ∉ S₀ := fun hv => h (hΔ.1 hv)
  have htail : C.TameOutside m p ((ξ) χ) (η Ω) (T₀.disjSum Finset.univ) f u := by
    refine h.tameOutside C hχ hΔ.2.1 (fun v hv' => hv ⟨v,hsub hv'⟩)
      (fun v hv' => hs v (hsub hv')) (fun v hv' => (ht ⟨v,hsub hv'⟩).1) ?_
    intro v hv'
    let w : W := ⟨v,hsub hv'⟩
    exact (ht w).2.trans (C.correctedCoverUnit_trivial w.val (hv w) _ (hΔ.2.2 w).1 ((hΔ.2.2 w).2 hv'))
  have hout (w : W) : C.LocalTest ((place₀) w) (f ((place₀) w)) (u ((place₀) w)) := by
    rw [(ht w).1,(ht w).2]
    let : MeasurableSpace (Subgroup.center (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K w.val).Completion)) :=
      inferInstanceAs (MeasurableSpace (Subgroup.center ((L) ((place₀) w))))
    exact C.localTest_corrected w.val (hv w) (m ((place₀) w)) (p ((place₀) w)) (hΔ.2.2 w).1
  have hlc (v : Global.FinitePlace K) : IsLocallyConstant (f (.inl v)) ∧ IsLocallyConstant (u (.inl v)) := by
    by_cases h : v ∈ S₀
    · exact ⟨(sel ⟨v,h⟩).2.1,(sel ⟨v,h⟩).2.2.1⟩
    let w : W := ⟨v,h⟩
    change IsLocallyConstant (f ((place₀) w)) ∧ IsLocallyConstant (u ((place₀) w))
    rw [(ht w).1,(ht w).2]
    have he := C.localCoverChange_homeo w.val (hv w) (hΔ.2.2 w).1
    have constant_scale {X : Type} [TopologicalSpace X] {f : X → ℂ} (a : ℂ)
        (hf : IsLocallyConstant f) : IsLocallyConstant (a • f) := hf.comp (fun x => a * x)
    refine ⟨constant_scale _ (kpTraceLinearTailUnit_test (r := r+1) w.val).1,?_⟩
    let e := C.localCoverChange w.val (hΔ.2.2 w).1.equiv
    unfold correctedCoverUnit scaledCoverUnit
    exact (constant_scale _ (C.tameUnit_test w.val (hv w)).1).comp_continuous
      (e.toEquiv.continuous_symm_iff.mpr he.isOpenMap)
  have hlocal : ∀ w ∈ T₀.disjSum (Finset.univ : Finset ∞K), C.LocalTest w (f w) (u w) := by
    rintro (v|w) _
    · by_cases h' : v ∈ S₀
      · exact (sel ⟨v,h'⟩).1
      · exact hout ⟨v,h'⟩
    · exact hi w
  refine ⟨f,u,hF,hU,fun z => (hg _ z).trans (hpower.linearTensor z).symm,?_,
    htail.assemble C (h.averages C) hlocal,ht,?_,?_⟩
  · intro w
    simp only [u,archScale,radialCoverFamily,hpower.2 w]
  · exact ⟨⟨_,fun _ hv' => Finset.inl_mem_disjSum.mpr (hΔ.1 hv'),htail,hlocal⟩,
      fun w => linear_unramified w.val hχ (hs w.val w.property) _ (h.2.2.2.1 w.val),
      fun v hv' => (sel ⟨v,hv'⟩).2.2.2.1,hm⟩
  intro _ _ μᵥ _
  let v₀ := q false
  let v₁ := q true
  have h₀ : v₀ ∈ Set.range q := ⟨_,rfl⟩
  have h₁ : v₁ ∈ Set.range q := ⟨_,rfl⟩
  have hI : (A v₀).IntegralPair (x v₀) := by rw [hx.1 _ h₀]; exact hy false
  refine ⟨v₀.val,k.val,d v₀,a v₀,e v₀,x v₀,v₀.property,k.property,?_,hI,hF v₀,hU v₀,(hp v₀).2.2.2,?_⟩
  · have h₁' := sel v₁
    rw [eq_true h₁] at h₁'
    exact ⟨hl,hc μᵥ,hlc,v₁.val,fun he => hq.ne (by decide : true ≠ false) (Subtype.ext he),_,_,h₁'⟩
  · erw [hF k,hU k]
    exact C.selected_regular (d k) _ _ _ hx.2.2.2.1 (fun z hz => (hx.2.2.2.2 z hz).2)

end KPTraceCoverData
end Langlands.KazhdanPatterson
