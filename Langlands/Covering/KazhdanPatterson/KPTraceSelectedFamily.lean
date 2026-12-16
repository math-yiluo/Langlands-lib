import Langlands.Covering.KazhdanPatterson.KPTraceSelectedTensor

/-! # Simultaneous choice of the selected local factors -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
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
local notation "j" => WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs
local notation "Ωᵥ" => kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open scoped NNReal
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
open scoped RestrictedProduct
open HarmonicAnalysis HarmonicAnalysis.Distribution
set_option maxRecDepth 8192
local notation "Fᵥ" => fun w : V => KTheory.placeCompletion K w

omit [NeZero n] in
theorem continuous_placeInclusion (i : V) : Continuous (kpPlaceIdeleInclusion i) := by
  apply Units.continuous_map
  let S : Set V := {i}ᶜ
  let f : (Fᵥ) i → Πʳ w, [(Fᵥ) w, O w]_[Filter.principal S] :=
    fun g => ⟨Pi.mulSingle i g, fun w hw => by
      have hwi : w ≠ i := hw
      simp [Pi.mulSingle_eq_of_ne hwi]⟩
  have hf : Continuous f := RestrictedProduct.continuous_rng_of_principal.mpr (_root_.continuous_mulSingle i)
  have hS : Filter.cofinite ≤ Filter.principal S := by simp [S]
  exact (kpNumberFieldAdeleHomeomorph (K := K)).continuous.comp
    ((RestrictedProduct.continuous_inclusion hS).comp hf)

variable {S₀ : Finset (Global.FinitePlace K)} {v₀ v₁ : Global.FinitePlace K}
local notation "F" => fun v : S₀ => (HeightOneSpectrum.adicAbv K v.1).Completion
local notation "G" => fun v : S₀ => GeneralLinear (r+1) ((F) v)
local notation "E" => fun v : S₀ => (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ).Extension
local notation "i" => fun v : S₀ => (Sum.inl v.1 : V)
private local instance (v : Global.FinitePlace K) : Fintype (rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion) :=
  Fintype.ofFinite _

/-- The same local scalar multipliers work for all elliptically supported pairs
on the prescribed set of places. -/
def SelectedScales (v₀ v₁ : Global.FinitePlace K)
    [msL : ∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (p : ∀ w : V, Measure (Subgroup.center (B w)))
    (ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ) (η : ∀ w : V, Subgroup.center (B w) →* ℂˣ)
    (ω : ∀ v : S₀, ((F) v)ˣ →* ℂˣ) [∀ v : S₀, TopologicalSpace ((E) v)] [∀ v : S₀, IsTopologicalGroup ((E) v)]
    [∀ v : S₀, MeasurableSpace ((E) v)] [∀ v : S₀, MeasurableSpace ((F) v)ˣ]
    (μ : ∀ v, Measure ((F) v)ˣ) (ν : ∀ v, Measure (Subgroup.center ((E) v)))
    (v : S₀) (a b : ℝ≥0) : Prop :=
  letI : MeasurableSpace ((G) v) := borel _
  0 < a ∧ 0 < b ∧ ∀ d : KPComparisonPair (kpFinitePlace_natCast_ne_zero v.1)
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v.1 0 C.hc C.ρ)
      (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.1) c
      (kpFinitePlaceCoefficientCharacter hζ v.1 C.ε.val C.ε.property) (μ v) (ν v) (ω v)
      (v.1 = v₀) (v.1 = v₁), d.HasEllipticSupport →
    let f := (a : ℂ) • (d.f : (G) v → ℂ)
    let u := C.kpTraceSelectedFactor v.1 b d.ft
    C.SelectedTest v.1 (v.1 = v₀) (v.1 = v₁) f (@centerAverage _ _ (msL (i v)) (m (i v)) (ξ (i v)) f) u
      (centerAverage (p (i v)) (η (i v)) u)

theorem RealizesTensor.exists_selectedScales [MeasurableSpace (Subgroup.center H)] [MeasurableSpace (Subgroup.center M)]
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {α : Measure ℝ≥0ˣ} {ν : Measure (Subgroup.center H)} {ρ : Measure (Subgroup.center M)}
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {b t : ℂ} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ} {ψ : Subgroup.center M →* ℂˣ}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    (h : C.RealizesTensor α ν ρ m p b t χ Ω ψ ξ η)
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w, (m w).IsHaarMeasure]
    (v₀ v₁ : Global.FinitePlace K) (ω : ∀ v : S₀, ((F) v)ˣ →* ℂˣ)
    (hω : ∀ v z, ω v z = centralIdeleCharacter K χ (kpPlaceIdeleInclusion (i v) z))
    [top : ∀ v : S₀, TopologicalSpace ((E) v)] [∀ v : S₀, IsTopologicalGroup ((E) v)]
    [∀ v : S₀, T2Space ((E) v)] :
    letI := C.topology
    letI := C.group
    ∀ [∀ w : V, BorelSpace (Subgroup.center (B w))] [∀ w, (p w).IsHaarMeasure],
    (∀ v : S₀, IsHomeomorph (j v.val)) →
    letI : ∀ v : S₀, MeasurableSpace ((E) v) := fun _ => borel _
    letI : ∀ v : S₀, MeasurableSpace ((F) v)ˣ := fun _ => borel _
    ∀ (μZ : ∀ v, Measure ((F) v)ˣ) [∀ v, (μZ v).IsHaarMeasure]
      (μZt : ∀ v, Measure (Subgroup.center ((E) v))) [∀ v, (μZt v).IsHaarMeasure],
    ∃ a b : S₀ → ℝ≥0, ∀ v, C.SelectedScales (S₀ := S₀) v₀ v₁ m p ξ η ω μZ μZt v (a v) (b v) := by
  let := C.topology
  let := C.group
  intro _ _ hj
  let : ∀ v : S₀, MeasurableSpace ((E) v) := fun _ => borel _
  let : ∀ v : S₀, MeasurableSpace ((F) v)ˣ := fun _ => borel _
  intro μZ hμZ μZt hμZt
  suffices ∀ v : S₀, ∃ a b, C.SelectedScales (S₀ := S₀) v₀ v₁ m p ξ η ω μZ μZt v a b by
    choose a b hab using this
    exact ⟨a,b,hab⟩
  intro v
  obtain ⟨S⟩ := C.exists_twistedSplitting v.val
  have hs : S.topology = top v := by
    have ht := (hj v).isQuotientMap.eq_coinduced
    let : TopologicalSpace ((E) v) := S.topology
    exact (C.isHomeomorph_twisted v.val S).isQuotientMap.eq_coinduced.trans ht.symm
  have : BorelSpace ((F) v)ˣ := ⟨rfl⟩
  obtain ⟨_,_,_,ht,hsc,hlc,_⟩ := C.tensorTopology (Nat.succ_ne_zero r)
  let : MeasurableSpace (Subgroup.center (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v.val).Completion)) := inferInstanceAs (MeasurableSpace (Subgroup.center ((L) (i v))))
  have : BorelSpace (Subgroup.center (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v.val).Completion)) := inferInstanceAs (BorelSpace (Subgroup.center ((L) (i v))))
  let m₀ : Measure (Subgroup.center (GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v.val).Completion)) := m (i v)
  have : m₀.IsHaarMeasure := inferInstanceAs (m (i v)).IsHaarMeasure
  have : T2Space ((B) (i v)) := ht _
  have : LocallyCompactSpace ((B) (i v)) := hlc _
  have : SecondCountableTopology ((B) (i v)) := hsc _
  obtain ⟨a,b,ha,hb,hf⟩ := (C.exists_selectedTest v.val) m₀ (p (i v)) (μZ v) S hs (μZt v)
  have hc : Continuous (ω v) := by
    change Continuous fun z => ω v z
    simp only [hω]
    exact (centralIdeleCharacter K χ).continuous.comp (continuous_placeInclusion (i v))
  refine ⟨a,b,ha,hb,?_⟩
  exact fun d hd => hf χ Ω h.1 (ω v) (ξ (i v)) (η (i v)) (hω v)
    (fun z => (h.2.2.2.1 v.val z).trans (hω v z).symm) hc (h.2.2.2.2.1 v.val) d hd

omit [NeZero n] in
/-- Replace precisely the finite factors in the prescribed set. -/
def replaceFinite {Y : V → Type} (b : ∀ w, Y w) (a : ∀ v : S₀, Y (i v)) : ∀ w, Y w
  | .inl v => if h : v ∈ S₀ then a ⟨v,h⟩ else b (.inl v)
  | .inr v => b (.inr v)

omit [NeZero n] [NumberField K] in
theorem replaceFinite_of_mem {Y : V → Type} (b : ∀ w, Y w) (a : ∀ v : S₀, Y (i v))
    (v : Global.FinitePlace K) (hv : v ∈ S₀) : replaceFinite b a (.inl v) = a ⟨v,hv⟩ := by
  simp only [replaceFinite, dite_eq_left hv]

omit [NeZero n] [NumberField K] in
theorem replaceFinite_of_notMem {Y : V → Type} (b : ∀ w, Y w) (a : ∀ v : S₀, Y (i v))
    (v : Global.FinitePlace K) (hv : v ∉ S₀) : replaceFinite b a (.inl v) = b (.inl v) := by
  simp only [replaceFinite, dite_eq_right hv]

/-- The remaining factors can be kept fixed while varying the selected pairs. -/
theorem SelectedScales.fill
    [msL : ∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))] [∀ w : V, MeasurableSpace (B w)]
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    {ω : ∀ v : S₀, ((F) v)ˣ →* ℂˣ} [∀ v : S₀, TopologicalSpace ((E) v)] [∀ v : S₀, IsTopologicalGroup ((E) v)]
    [∀ v : S₀, MeasurableSpace ((E) v)] [∀ v : S₀, MeasurableSpace ((F) v)ˣ]
    {μ : ∀ v, Measure ((F) v)ˣ} {ν : ∀ v, Measure (Subgroup.center ((E) v))}
    {a b : S₀ → ℝ≥0} (ha : ∀ v, C.SelectedScales (S₀ := S₀) v₀ v₁ m p ξ η ω μ ν v (a v) (b v))
    (h₀ : v₀ ∈ S₀) (h₁ : v₁ ∈ S₀) {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (ht : C.TameOutside m p ξ η (S₀.disjSum Finset.univ) f u)
    (hi : ∀ w : NumberField.InfinitePlace K, C.LocalTest (.inr w) (f (.inr w)) (u (.inr w)))
    (hm : kpTraceInfiniteMatch C (fun w => centerAverage (m w) (ξ w) (f w))
      (fun w => centerAverage (p w) (η w) (u w)))
    (hl : kpTraceLinearArchSmooth f) (μᵥ : ∀ w : V, Measure (B w)) :
    letI := C.topology
    kpTraceArchConvolution D μᵥ C.ε.val u →
    letI : ∀ v : S₀, MeasurableSpace ((G) v) := fun _ => borel _
    ∀ d : ∀ v : S₀, KPComparisonPair (kpFinitePlace_natCast_ne_zero v.1)
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v.1 0 C.hc C.ρ)
      (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v.1) c
      (kpFinitePlaceCoefficientCharacter hζ v.1 C.ε.val C.ε.property) (μ v) (ν v) (ω v)
      (v.1 = v₀) (v.1 = v₁), (∀ v, (d v).HasEllipticSupport) →
    C.SelectedTensor S₀ v₀ v₁ m p ξ η μᵥ
      (replaceFinite (Y := fun w => (L) w → ℂ) f (fun v : S₀ => (a v : ℂ) • ((d v).f : (L) (i v) → ℂ)))
      (replaceFinite (Y := fun w => B w → ℂ) u (fun v : S₀ => C.kpTraceSelectedFactor v.val (b v) (d v).ft)) := by
  let := C.topology
  intro hc
  let : ∀ v : S₀, MeasurableSpace ((G) v) := fun _ => borel _
  intro d hd
  refine ⟨h₀,h₁,?_,?_,hi,hm,hl,hc⟩
  · rintro (v | w) hv
    · have hv' : v ∉ S₀ := fun h => hv (Finset.inl_mem_disjSum.mpr h)
      erw [replaceFinite_of_notMem _ _ v hv', replaceFinite_of_notMem _ _ v hv']
      exact ht _ hv
    · exact False.elim (hv (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)))
  · intro v hv
    dsimp only
    erw [replaceFinite_of_mem _ _ v hv, replaceFinite_of_mem _ _ v hv]
    exact (ha ⟨v,hv⟩).2.2 (d ⟨v,hv⟩) (hd ⟨v,hv⟩)

end KPTraceCoverData
end Langlands.KazhdanPatterson
