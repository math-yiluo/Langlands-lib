import Langlands.Covering.KazhdanPatterson.KPJointCoverPresentation

/-! # Transport of compact convolution factors through outside words -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option Elab.async false
set_option maxRecDepth 8192
open MeasureTheory
open scoped CompactlySupported
namespace Langlands.KazhdanPatterson

section TestAction
variable {M E : Type*} [Group M] [TopologicalSpace M] [MeasurableSpace M]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {μ : Measure M} {π : Representation ℂ M E} {S : E →L[ℂ] E}

/-- An operator given by the action of a continuous compactly supported test. -/
def HasTestAction (μ : Measure M) (π : Representation ℂ M E) (S : E →L[ℂ] E) : Prop :=
  ∃ f : C_c(M, ℂ), ∀ x, S x = ∫ y, f y • π y x ∂μ

variable [IsTopologicalGroup M] [BorelSpace M] [T2Space M] [μ.IsHaarMeasure] [SigmaFinite μ]
  (hn : ∀ g x, ‖π g x‖ = ‖x‖) (hc : ∀ x, Continuous fun g => π g x)

include hn hc in
theorem HasTestAction.insert {X : Type*} [TopologicalSpace X] [T2Space X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (hS : HasTestAction μ π S)
    (ν : Measure X) [SigmaFinite ν] [IsFiniteMeasureOnCompacts ν]
    {j : X → M} {b : X → ℂ} (hj : Continuous j) (hb : Continuous b) (hB : HasCompactSupport b)
    (L : E →L[ℂ] E) (hL : ∀ x, L x = ∫ a, b a • π (j a) x ∂ν) : HasTestAction μ π (L * S) := by
  obtain ⟨f,hf⟩ := hS
  have h := kpTraceInsert.test ν hj hb hB f.continuous f.hasCompactSupport
  let g : C_c(M, ℂ) :=
    { toFun := kpTraceInsert ν j b f
      continuous_toFun := h.1
      hasCompactSupport' := h.2 }
  let R : M →* E →L[ℂ] E := {
    toFun m := (π m).mkContinuous 1 (fun x => by rw [one_mul,hn])
    map_one' := by ext1 x; exact LinearMap.congr_fun (map_one π) x
    map_mul' m n := by ext1 x; exact LinearMap.congr_fun (map_mul π m n) x }
  refine ⟨g,fun x => ?_⟩
  rw [mul_apply_eq_comp, hL, hf]
  exact (kpTraceInsert.integral ν μ R x (hc x) hj hb hB f.continuous f.hasCompactSupport).symm

include hn hc in
theorem HasTestAction.word {W : Type*} {X : W → Type*}
    [∀ w, TopologicalSpace (X w)] [∀ w, T2Space (X w)] [∀ w, SecondCountableTopology (X w)]
    [∀ w, MeasurableSpace (X w)] [∀ w, BorelSpace (X w)] (hS : HasTestAction μ π S)
    (ν : ∀ w, Measure (X w)) [∀ w, SigmaFinite (ν w)] [∀ w, IsFiniteMeasureOnCompacts (ν w)]
    {j : ∀ w, X w → M} {b : ∀ w, X w → ℂ} (hj : ∀ w, Continuous (j w))
    (hb : ∀ w, Continuous (b w)) (hB : ∀ w, HasCompactSupport (b w))
    (L : W → E →L[ℂ] E) (hL : ∀ w x, L w x = ∫ a, b w a • π (j w a) x ∂ν w)
    (l : List W) : HasTestAction μ π ((l.map L).prod * S) := by
  induction l with
  | nil => simpa using hS
  | cons w l ih =>
    rw [List.map_cons, List.prod_cons, mul_assoc]
    exact ih.insert hn hc (ν w) (hj w) (hb w) (hB w) (L w) (hL w)

end TestAction

namespace KPTraceCoverData
open _root_.MeasureTheory Global KTheory GlobalClassFieldTheory.Reciprocity IsDedekindDomain
open Langlands.Analysis Langlands.TraceFormula Langlands.HarmonicAnalysis RestrictedTensor
open NormalizedTwoCocycle.Extension (projection inl)
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
local notation "D" => C.datum
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
private local instance (i : KTheory.NumberFieldPlace K) :
    IsTopologicalGroup (C.datum.localCocycle i).Extension := C.group i
private local instance : TopologicalSpace C.datum.cocycle.Extension := C.datum.adelicTopology
private local instance : IsTopologicalGroup C.datum.cocycle.Extension :=
  C.datum.adelic_isTopologicalGroup C.levels

variable {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
    (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [hfin : IsFiniteMeasure ν]
    {V : Finset (FinitePlace K)}
local notation "H" => Lp ℂ 2 ν
open KPArchRadial BaseChange Correspondence Unramified JacquetLanglands
open NumberField hiding FinitePlace InfinitePlace
open scoped NNReal
open private factor_coord from Langlands.Covering.KazhdanPatterson.KPTraceFiniteCoordinates
variable (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n)
local notation "W" => {v // v ∉ V}
local notation "Fv" => fun w : W => (HeightOneSpectrum.adicAbv K w.val).Completion
local notation "σ" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val 0 C.hc C.ρ
local notation "G" => fun w : W => ((σ) w).Extension
local notation "S" => fun w : W => C.tameSplit w.val (hv w)
local notation "B" => fun v : FinitePlace K => ((D).localCocycle (.inl v)).Extension
local notation "U" => fun w : W => kpLiftOpenSubgroup ((σ) w) ((S) w)
local notation "hU" => fun w : W => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w))
local notation "J" => fun w : W => ⇑(C.traceLocalEquiv w.val)
local notation "j" => fun w : W => kpFinitePlaceTwistedAdelicEmbedding hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs
local notation "ϖ" => fun w : W => (LocalFieldData.ofInstances ((Fv) w)).uniformizerUnit
local notation "hc" => fun w : W => C.continuous_twisted_orbit w.val ((S) w) ν hν hfin
local notation "t₀" => fun w : W => ((S) w).topology
local notation "tg₀" => fun w : W => ((S) w).isTopologicalGroup
local notation "t₂₀" => fun w : W => by
  have := LocalFieldTopology.generalLinear_t2Space ((Fv) w) 2
  exact ((S) w).t2Space
local notation "m" => C.jointTameHaar hv
local notation "hm" => C.jointTameHaar_isHaar hv
local notation "F" => fun w : W => kpCoverStandardTest ((σ) w) (m w) ((U) w) ((hU) w) ((ϖ) w)
variable (l : List ({v // v ∉ V} × Fin 3 × Bool))
local notation "M" => (D).cocycle.Extension ⧸ kpSplitCentreLift D
local notation "R" => kpSplitCentreQuotientAction D ν hν
local notation "Letter" => W × Fin 3 × Bool
variable [MeasurableSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
    [BorelSpace (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)]
    {μ : Measure (C.datum.cocycle.Extension ⧸ kpSplitCentreLift C.datum)} [μ.IsHaarMeasure]
private local instance : T2Space M := kpSplitCentreQuotient_t2Space D C.levels C.proj (by decide)
  (fun b => Subtype.ext b.property)
private local instance : SecondCountableTopology M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).1
private local instance : LocallyCompactSpace M := (kpSplitCentreQuotient_countable_lc D C.levels C.proj).2
open private quotient_norm quotient_continuous from Langlands.Covering.KazhdanPatterson.KPJointCoverOperator

/-- Inserting a tame word preserves the compact test property of an arbitrary
left factor on the quotient by the split centre. -/
theorem jointTameOperator_test {A : H →L[ℂ] H} (ha : HasTestAction μ R A) :
    HasTestAction μ R (C.jointTameOperator hν hv l * A) := by
  let t : ∀ w, TopologicalSpace ((G) w) := t₀
  have tg : ∀ w, IsTopologicalGroup ((G) w) := tg₀
  have t₂ : ∀ w, T2Space ((G) w) := t₂₀
  let ms : ∀ w, MeasurableSpace ((G) w) := fun _ => borel _
  have bs : ∀ w, BorelSpace ((G) w) := fun _ => ⟨rfl⟩
  have hμ : ∀ w, (m w).IsHaarMeasure := hm
  have sc : ∀ w, SecondCountableTopology ((G) w) := fun w => localSplit_secondCountableTopology _ ((S) w)
  have lc : ∀ w, LocallyCompactSpace ((G) w) := fun w => ((S) w).locallyCompactSpace
  have hj (w : W) : ⇑((j) w) = (D).localEmbedding (.inl w.val) ∘ (J) w := by
    funext y
    exact (factor_coord (WeilHilbertSymbol.kpFinitePlaceCoverEquiv hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs)
      (kpFinitePlaceTwistedCoverEquiv hζ w.val 0 C.hc C.ρ) ((D).localEmbedding (.inl w.val))
      (WeilHilbertSymbol.kpFinitePlaceAdelicEmbedding hζ w.val 0 C.hc C.ρ C.hJ C.s C.hs)
      (kpFinitePlaceAdelicEmbedding_apply hζ 0 C.hc C.ρ C.hJ C.s C.hs w.val) y).symm
  have ht (w : W) : Continuous ((j) w) := by
    let := C.topology
    rw [hj]
    exact ((D).continuous_localEmbedding C.levels _).comp (C.traceLocalHomeomorph w.val ((S) w)).symm.continuous
  let q := QuotientGroup.mk' (kpSplitCentreLift D)
  have hq : Continuous q := continuous_quot_mk
  let b := kpTraceWordTest («G» := G) («m» := 1) m U hU F
  let L (w : Letter) := kpLocalHeckeOperator hν (m w.1) ((j) w.1) ((hc) w.1) (b w)
  exact ha.word (X := fun w : Letter => (G) w.1) (quotient_norm C hν) (quotient_continuous C hν)
    (fun w => m w.1) (fun w => hq.comp (ht w.1)) (fun w => (b w).continuous)
    (fun w => (b w).hasCompactSupport) L (fun _ _ => rfl) l

end KPTraceCoverData
end Langlands.KazhdanPatterson
