import Langlands.Covering.KazhdanPatterson.KPTraceCorrectedProduct
import Langlands.Covering.KazhdanPatterson.KPTraceCorrectedCoverWeight

/-! # Product compressions on the corrected central Satake fibre -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 11000000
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
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
set_option maxRecDepth 8192
local notation "Z" => Subgroup.center (D).cocycle.Extension
open TraceFormula AdelicBlockDeterminantCharacter kpTraceCentreCoordinates
open scoped NNReal
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
open BaseChange JacquetLanglands
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
local notation "σ" => C.rationalLift
local notation "P" => kpSplitCentreQuotientProjection D (Nat.succ_ne_zero r)

open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation
open scoped _root_.CategoryTheory.MonObj

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
open GeneralLinearGroupPoints
local notation "μG₀" => Measure.map (normOneAdelicHomeomorph K (r+1))
  (Measure.haar : Measure (normOneSubgroup K GLG))
variable {S₀ : Finset (Global.FinitePlace K)}
local notation "W" => {v // v ∉ S₀}
open Langlands.Correspondence Langlands.Unramified CompletionPadic KPSphericalCuspidalFamily
open GeneralLinear.Iwasawa (IsUniformizingElement)
set_option synthInstance.maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
open ArchimedeanGL HarmonicAnalysis
attribute [local instance] kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup
local notation "H" => AdelicGL.determinantNormOne K (r+1)
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "R" => ∀ i : ↥(kpArchimedeanPlaces K), (B) i.val
local notation "place₀" => fun v : W => (Sum.inl v.val : V)
local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
local notation "tame" => kpNumberFieldTamePlaces (K := K) n

open Langlands.Covering.GenuineAutomorphic Langlands.UnitaryOccurrence
open scoped KPTracePlace
local notation "Δ" => ∀ w : W, ((σ₀) w).Extension →* rootsOfUnity n (HeightOneSpectrum.adicAbv K w.val).Completion
local notation "J" => fun w => GeneralLinearGroup.integralSubgroup (Fin (r+1)) (kpNumberFieldIntegralRings w)

/-- The ordinary test can be paired with a covering test satisfying the
standard unit equations outside the selected places. The trivial character
here serves only to record these equations for the linear weight formula. -/
def LinearCompanion (S₀ : Finset (Global.FinitePlace K))
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    (m : ∀ w : V, Measure (Subgroup.center ((L) w))) (p : ∀ w : V, Measure (Subgroup.center (B w)))
    (ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ) (F : ∀ w : V, (L) w → ℂ) : Prop :=
  letI := C.topology
  ∃ T : ∀ w : V, B w → ℂ, C.TameOutside m p ξ (fun _ => 1) (S₀.disjSum Finset.univ) F T ∧
    kpTraceTensorFactors D C.ε.val F T


theorem AuxiliaryTail.linearCompanion
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η₀ : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w, (m w).IsHaarMeasure]
    {F : ∀ w : V, (L) w → ℂ} {T : ∀ w : V, B w → ℂ}
    (hm : C.AuxiliaryTail S₀ m p ξ η₀ F T) (ha : C.TensorAverages m p ξ η₀)
    {Ω : Z →* ℂˣ} {T₀ : Finset (Global.FinitePlace K)} {hv : ∀ w : W, (place₀) w ∈ tame} {δ₀ : Δ}
    (hΔ : C.CorrectedPlaces Ω S₀ T₀ hv δ₀) (hu : hΔ.Units C m p F T) :
    letI := C.topology
    letI := C.group
    ∀ [∀ w : V, BorelSpace (Subgroup.center (B w))] [∀ w, (p w).IsHaarMeasure],
    C.LinearCompanion S₀ m p ξ F := by
  let := C.topology
  let := C.group
  intro _ _
  let A := S₀.disjSum (Finset.univ : Finset (NumberField.InfinitePlace K))
  let U : ∀ w : V, B w → ℂ := fun w => if w ∈ A then T w else
    (kpTraceUnitScale (p w) (((J) w).comap (projection ((D).localCocycle w))) : ℂ) • kpTraceTailUnit D C.ε.val w
  have ht : C.TameOutside m p ξ (fun _ => 1) A F U := by
    rintro (v|w) hw
    · let y : W := ⟨v,fun h => hw (Finset.inl_mem_disjSum.mpr h)⟩
      exact ⟨hv y,hm.2.1 y,fun _ _ => rfl,(hu y).1,ite_eq_right hw⟩
    · exact (hw (Finset.inr_mem_disjSum.mpr (Finset.mem_univ _))).elim
  refine ⟨U,ht,ha.assemble C A F U ?_ (fun w hw => ⟨(ht w hw).1,(ht w hw).2.2.2⟩)⟩
  obtain ⟨S,hS,hout,hlocal⟩ := hm.1
  intro w hw
  have he : U w = T w := ite_eq_left hw
  rw [he]
  apply hlocal
  cases w with
  | inl v => exact hS v (Finset.inl_mem_disjSum.mp hw)
  | inr v => exact Classical.byContradiction fun h => (show False from (hout (.inr v) h).1)

variable [CompactSpace (AdeleQuotient K)] [Fintype ↥(kpArchimedeanPlaces K)]
  [MeasurableSpace (∀ i : ↥(kpArchimedeanPlaces K), (C.datum.localCocycle i.val).Extension)]

private local instance (w : W) : Semiring (SphericalHeckeAlgebra (padicField w.val) r) := inferInstance
private local instance (w : W) : Algebra ℂ (SphericalHeckeAlgebra (padicField w.val) r) := inferInstance

/-- Apply auxiliary isolation to every assembled tensor. The index and its
local representations are fixed across the resulting comparisons. -/
theorem CorrectedProductAssembly.compressions (d : ∀ v : S₀, C.Component v.val)
    [MeasurableSpace H] [MeasurableSpace M]
    [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {α : Measure ℝ≥0ˣ} {ν : Measure (Subgroup.center H)} {ρ : Measure (Subgroup.center M)}
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {b t : ℂ} {χ : IdeleClassGroup (𝓞 K) K →ₜ* ℂˣ} {Ω : Z →* ℂˣ} {ψ : Subgroup.center M →* ℂˣ}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η₀ : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    (h : C.RealizesTensor α ν ρ m p b t χ Ω ψ ξ η₀)
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w, (m w).IsHaarMeasure]
    [α.IsHaarMeasure] [α.IsMulRightInvariant]
    [∀ w, MeasurableSpace (B w)] (μᵥ : ∀ w : V, Measure (B w))
    (S : KPLinearIndex K r)
    (hs : ∀ v ∉ S₀, ∃ φ : S.val.realization.Space, φ ≠ 0 ∧
      ∀ k ∈ FiniteAdelicGL.localIntegral K (r+1) v, S.val.realization.localRepresentation v k φ = φ)
    (horb : KPSphericalOrbitalTransferStatement) (hr : 2 ≤ r+1)
    {T₁ : Finset (Global.FinitePlace K)} {hv : ∀ w : W, (place₀) w ∈ tame} {δ₀ : Δ}
    (hΔ : C.CorrectedPlaces Ω S₀ T₁ hv δ₀)
    {w : Subgroup.center H → ℂ} {z : Subgroup.center M → ℂ} (hw : C.Cutoffs w z)
    {Q : S₀ → Prop} {y : ∀ v : S₀, (C.tracePlace (d v)).Test} {k : S₀}
    {a e : S₀ → ℝ≥0} {β : Measure (R)} {g : ℕ → SmoothCompactKernel K (r+1)}
    {U : ℕ → ∀ w : V, B w → ℂ} {l s : ℂ}
    (hasm : C.CorrectedProductAssembly S₀ d hΔ m p ξ η₀ Q y k a e g U)
    (hlinear : C.ProductLinearWeight S₀ d α ν b w m a S χ l) :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    letI := (D).adelic_isTopologicalGroup C.levels
    ∀ [∀ w : V, BorelSpace (Subgroup.center (B w))] [∀ w, (p w).IsHaarMeasure]
      [∀ w, BorelSpace (B w)] [∀ w, (μᵥ w).IsHaarMeasure]
      [BorelSpace (R)] [β.IsHaarMeasure]
      [BorelSpace M] [BorelSpace H] [ν.IsHaarMeasure] [ρ.IsHaarMeasure]
      {δ : Measure (KPAutomorphicQuotient D σ)} (hδ : IsKPQuotientRightInvariant D σ δ),
    δ ≠ 0 → ∀ [IsFiniteMeasure δ] {μG : Measure M} [μG.IsHaarMeasure] [μG.IsMulRightInvariant],
    μG.map P = μG₀ →
    C.CorrectedCoverWeight S₀ d hΔ α ρ μG m p t ψ z β e s →
    let G₀ := fun w : W => ((σ₀) w).Extension
    let S₁ := fun w : W => C.tameSplit w.val (hv w)
    let topG : ∀ w, TopologicalSpace (G₀ w) := fun w => (S₁ w).topology
    let _tg : ∀ w, IsTopologicalGroup (G₀ w) := fun w => (S₁ w).isTopologicalGroup
    let _t₂ : ∀ w, T2Space (G₀ w) := fun w => by
      have := LocalFieldTopology.generalLinear_t2Space (HeightOneSpectrum.adicAbv K w.val).Completion (r+1)
      exact (S₁ w).t2Space
    let _sc : ∀ w, SecondCountableTopology (G₀ w) := fun w =>
      localSplit_secondCountableTopology ((σ₀) w) (S₁ w)
    let ms : ∀ w, MeasurableSpace (G₀ w) := fun _ => borel _
    let _bs : ∀ w, BorelSpace (G₀ w) := fun _ => ⟨rfl⟩
    ∀ (μt : ∀ w, Measure (G₀ w)) [∀ w, (μt w).IsHaarMeasure]
      (ϖ : ∀ w : W, (HeightOneSpectrum.adicAbv K w.val).Completionˣ),
    (∀ w : W, IsUniformizingElement (ValuativeRel.valuation (HeightOneSpectrum.adicAbv K w.val).Completion) (ϖ w)) →
    let π := kpL2RightAction δ hδ
    ∀ {𝓑 : Set (Submodule ℂ (Lp ℂ 2 δ))},
    (∀ X ∈ 𝓑, IsIrreducibleSubrepresentation π X) →
    𝓑.Pairwise (fun X Y => X ⟂ Y) → (sSup 𝓑).topologicalClosure = discretePart π →
    C.ProductCompressions (fun v => C.tracePlace (d v)) (fun v => C.modelWeight S (d v)) Q y k S g β U l s := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  let := (D).adelic_isTopologicalGroup C.levels
  intro _ _ _ _ _ _ _ _ _ _ δ hδ hn hfin μG _ _ hμ hcover
    G₀ S₁ topG tg t₂ sc ms bs μt hμt ϖ hϖ π 𝓑 hi ho hd
  let idx := kpTraceLinearIndex.of_fixed S.val S.property hs
  let ev := fun Z₀ : hΔ.traceIndex C hδ 𝓑 => fun w : W =>
    hΔ.parameter C w hδ (μt w) (ϖ w) Z₀.val
  let Z₀ := fun y : kpTraceFiber (kpTraceSatakeFamily («V» := S₀) (r := r) ev) idx => y.val.val
  let I := kpTraceCentralIndex hδ Ω Z₀
  let X := fun i : I => Z₀ i.val
  have hX : ∀ i, IsKPDiscreteAutomorphicRepresentation δ hδ C.ε.val (X i) :=
    fun i => i.val.val.property.2.1
  choose q hq hformula using fun i : I => hcover hδ i.val.val i.property
  refine ⟨δ,hδ,hfin,𝓑,I,X,hX,q,?_⟩
  intro x hx j
  obtain ⟨F,T,hF,hT,hg,hU,hfac,hu₀,hm,haux⟩ := hasm x hx j
  obtain ⟨P₀,T₀,hP,hT₀,hsum⟩ := h.isolateAuxiliary C μᵥ (haux μᵥ) idx hm horb hr hΔ hu₀ hw
    hδ hn hμ μt ϖ hϖ hi ho hd
  have hreg : kpTraceLinearRegularity F := by
    obtain ⟨_,_,_,_,_,_,_,_,hreg,_⟩ := haux μᵥ
    exact (hreg.regular C).1
  refine ⟨T₀,T,hU,?_,?_⟩
  · change CompressionSum 𝓑 X T₀ 1 (linearClassWeight P₀ (kpLinearClass S)) at hsum
    obtain ⟨_,ht,hft⟩ := hm.linearCompanion C (h.averages C) hΔ hu₀
    rw [hlinear ht hft hreg x hF _ hg P₀ hP] at hsum
    exact hsum
  · intro i u hu
    exact hformula i hfac hu₀ x hT hu T₀ hT₀

end KPTraceCoverData
end Langlands.KazhdanPatterson
