import Langlands.Covering.KazhdanPatterson.KPJointTameWord
import Langlands.Covering.KazhdanPatterson.KPJointFiniteWord
import Langlands.Covering.KazhdanPatterson.KPUnitHeckeUnrestrictedProof
import Langlands.AllField.Representation.RankinSelberg.TwoBlockJacquetConvergenceProof

/-! # Rank-two standard words on compact finite factors -/
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory Global KTheory HarmonicAnalysis NumberField IsDedekindDomain
open GlobalClassFieldTheory.Reciprocity BaseChange Correspondence Unramified
open NormalizedTwoCocycle.Extension (inl projection)
open HarmonicAnalysis.Distribution
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ 2 0)
  {V : Finset (Global.FinitePlace K)}
  (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
    kpNumberFieldTamePlaces (K := K) n)
local notation "W" => {v // v ∉ V}
local notation "Fv" => fun v : Global.FinitePlace K => (HeightOneSpectrum.adicAbv K v).Completion
local notation "σ" => fun v => kpFinitePlaceTwistedCocycle hζ v 0 C.hc C.ρ
local notation "G" => fun w : W => ((σ) w.val).Extension
local notation "S" => fun w : W => C.tameSplit w.val (hv w)
local notation "L" => fun v : Global.FinitePlace K => GeneralLinear 2 ((Fv) v)
local notation "B" => fun v : Global.FinitePlace K => (C.datum.localCocycle (.inl v)).Extension
local notation "ε" => fun v => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "H" => fun v => WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
local notation "κ" => fun v => WeilHilbertSymbol.kpFinitePlaceLocalCocycle (r := 2) hζ v 0 C.hc C.ρ
local notation "U" => fun w : W => kpLiftOpenSubgroup ((σ) w.val) ((S) w)
local notation "hU" => fun w : W => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w))
local notation "J" => fun w : W => ⇑(C.traceLocalEquiv w.val)
local notation "ϖ" => fun w : W => (LocalFieldData.ofInstances ((Fv) w.val)).uniformizerUnit

variable (ν : ∀ w : {v // v ∉ V}, letI := (C.tameSplit w.val (hv w)).topology
    letI : MeasurableSpace (kpFinitePlaceTwistedCocycle hζ w.val 0 C.hc C.ρ).Extension := borel _
    Measure (kpFinitePlaceTwistedCocycle hζ w.val 0 C.hc C.ρ).Extension)
  (hν : ∀ w : {v // v ∉ V}, letI := (C.tameSplit w.val (hv w)).topology
    letI : MeasurableSpace (kpFinitePlaceTwistedCocycle hζ w.val 0 C.hc C.ρ).Extension := borel _
    (ν w).IsHaarMeasure)
  (l : List ({v // v ∉ V} × Fin 3 × Bool))

/-- Insert rank-two standard tests at tame places, using the normalized splitting and the
uniformizer of the completion in the covering coordinates. -/
def jointStandardWord (u : ∀ v, (B) v → ℂ) : ∀ v, (B) v → ℂ := by
  let t : ∀ w, TopologicalSpace ((G) w) := fun w => ((S) w).topology
  let tg : ∀ w, IsTopologicalGroup ((G) w) := fun w => ((S) w).isTopologicalGroup
  let t₂ : ∀ w, T2Space ((G) w) := fun w => by
    have := LocalFieldTopology.generalLinear_t2Space ((Fv) w.val) 2
    exact ((S) w).t2Space
  let m : ∀ w, MeasurableSpace ((G) w) := fun _ => borel _
  let b : ∀ w, BorelSpace ((G) w) := fun _ => ⟨rfl⟩
  let h : ∀ w, (ν w).IsHaarMeasure := hν
  let F := fun w : W => kpCoverStandardTest ((σ) w.val) (ν w) ((U) w) ((hU) w) ((ϖ) w)
  exact kpJointWordCover C («G» := G) ν U hU F J l u

private theorem linear_unit (v : Global.FinitePlace K) :
    kpTraceLinearTailUnit (r := 2) (.inl v) = kpIntegralUnitFunction (F := (Fv) v) := by
  funext x
  change (if x ∈ GeneralLinearGroup.integralSubgroup (Fin 2) (kpNumberFieldIntegralRings (.inl v))
    then (1 : ℂ) else 0) = _
  rw [kpNumberFieldIntegralRings_finite_eq v]
  rfl

private theorem cover_unit (w : W) :
    kpTraceTailUnit C.datum C.ε.val (.inl w.val) =
      kpCoveredIntegralUnitFunction ((σ) w.val) ((S) w) ((ε) w.val).val ∘ (C.traceLocalEquiv w.val).symm := by
  have he : kpTraceTailUnit C.datum C.ε.val (.inl w.val) ∘ (C.traceLocalEquiv w.val) =
      kpCoveredIntegralUnitFunction ((σ) w.val) ((S) w) ((ε) w.val).val := kpJointCompactUnit_eq C w.val (hv w)
  rw [← he, Function.comp_assoc, MulEquiv.self_comp_symm, Function.comp_id]

section Letters
open Automorphic CompletionPadic KPSphericalCuspidalFamily
attribute [local instance] CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace
private local instance (v : Global.FinitePlace K) : T2Space (FiniteLocalGL K 2 v) :=
  (padicField v).canonicalTopologicalData.generalLinearT2Space 2
private local instance (v : Global.FinitePlace K) : (sphericalHaar (padicField v) 1).IsHaarMeasure :=
  sphericalHaar_isHaar (padicField v) 1

private theorem ordinary_letter (w : W) :
    (fun z : Fin 3 × Bool => ⇑(kpTraceLinearLetter (r := 1) (w,z))) =
      fun z => kpTraceCornerLetter (standardHeckeElement (padicField w.val) 1 z.1) z.2 := by
  funext z
  rfl

private theorem covering_letter {ι : Type} {Y : ι → Type} [∀ w, Group (Y w)] [∀ w, TopologicalSpace (Y w)]
    [∀ w, IsTopologicalGroup (Y w)] [∀ w, MeasurableSpace (Y w)] [∀ w, BorelSpace (Y w)]
    [∀ w, T2Space (Y w)] (μ : ∀ w, Measure (Y w)) [∀ w, (μ w).IsHaarMeasure]
    (P : ∀ w, OpenSubgroup (Y w)) (hP : ∀ w, IsCompact (P w : Set (Y w)))
    (F : ∀ w, Fin 3 → Hecke.HeckeAlgebra.Corner (μ w) (P w) (hP w)) (w : ι) :
    (fun z : Fin 3 × Bool => ⇑(kpTraceWordTest (m := 1) μ P hP F (w,z))) =
      fun z => kpTraceCornerLetter (F w z.1) z.2 := by
  funext z
  rfl
end Letters

private theorem outside_word_match (ho : KPSphericalOrbitalTransferStatement) :
  let t : ∀ w, TopologicalSpace ((G) w) := fun w => ((S) w).topology
  let tg : ∀ w, IsTopologicalGroup ((G) w) := fun w => ((S) w).isTopologicalGroup
  let t₂ : ∀ w, T2Space ((G) w) := fun w => by
    have := LocalFieldTopology.generalLinear_t2Space ((Fv) w.val) 2
    exact ((S) w).t2Space
  let m : ∀ w, MeasurableSpace ((G) w) := fun _ => borel _
  let b : ∀ w, BorelSpace ((G) w) := fun _ => ⟨rfl⟩
  let h : ∀ w, (ν w).IsHaarMeasure := hν
  let F := fun w : W => kpCoverStandardTest ((σ) w.val) (ν w) ((U) w) ((hU) w) ((ϖ) w)
  ∀ w : W, C.WordMatch («G» := G) ν U hU F J w (kpTraceLinearTailUnit (.inl w.val))
    (kpTraceTailUnit C.datum C.ε.val (.inl w.val)) := by
  intro t tg t₂ m b h F w
  rw [linear_unit, cover_unit C hv w]
  intro k
  have hϖ : GeneralLinear.Iwasawa.IsUniformizingElement (ValuativeRel.valuation ((Fv) w.val)) ((ϖ) w) :=
    AllField.RankinSelberg.TwoBlockConvergence.uniformizerUnit_isUniformizingElement ((Fv) w.val)
  dsimp only
  erw [ordinary_letter w, covering_letter (Y := G) ν U hU F w]
  exact C.tameCompactWordMatch w.val (hv w) ho (le_refl 2) (ν w) ((U) w) ((hU) w) rfl hϖ k

include hν in
theorem jointStandardWord.matching (ho : KPSphericalOrbitalTransferStatement)
    (f : ∀ v : V, (L) v.val → ℂ) (u : ∀ v : V, ((σ) v.val).Extension → ℂ)
    (hm : ∀ v : V, IsAntiGenuine (inl ((σ) v.val)) ((ε) v.val).val (u v) ∧
      KPStarOrbitalMatch (kpFinitePlace_natCast_ne_zero v.val) ((κ) v.val) ((H) v.val) 0 (f v) (u v)) :
    kpJointFiniteData C (kpJointWordLinear l (kpJointFiniteLinear V f))
      (C.jointStandardWord hv ν hν l (kpJointFiniteCover C V u)) := by
  let t : ∀ w, TopologicalSpace ((G) w) := fun w => ((S) w).topology
  let tg : ∀ w, IsTopologicalGroup ((G) w) := fun w => ((S) w).isTopologicalGroup
  let t₂ : ∀ w, T2Space ((G) w) := fun w => by
    have := LocalFieldTopology.generalLinear_t2Space ((Fv) w.val) 2
    exact ((S) w).t2Space
  let m : ∀ w, MeasurableSpace ((G) w) := fun _ => borel _
  let b : ∀ w, BorelSpace ((G) w) := fun _ => ⟨rfl⟩
  let h : ∀ w, (ν w).IsHaarMeasure := hν
  let F := fun w : W => kpCoverStandardTest ((σ) w.val) (ν w) ((U) w) ((hU) w) ((ϖ) w)
  have h₀ := kpJointFiniteData_of_selected C V f u (C.tameUnitTransfer_of_unrestricted kpUnitHeckeUnrestricted) hv hm
  refine kpJointFiniteData.word («G» := G) ν U hU F J l h₀ ?_
  intro w
  rw [kpJointFiniteLinear, dite_eq_right w.property, kpJointFiniteCover, dite_eq_right w.property]
  exact outside_word_match C hv ν hν ho w

theorem jointStandardWord.schwartz {f : ∀ v, (L) v → ℂ} {u : ∀ v, (B) v → ℂ}
    (hs : kpJointFiniteSchwartz C f u) :
    kpJointFiniteSchwartz C (kpJointWordLinear l f) (C.jointStandardWord hv ν hν l u) := by
  let t : ∀ w, TopologicalSpace ((G) w) := fun w => ((S) w).topology
  let tg : ∀ w, IsTopologicalGroup ((G) w) := fun w => ((S) w).isTopologicalGroup
  let t₂ : ∀ w, T2Space ((G) w) := fun w => by
    have := LocalFieldTopology.generalLinear_t2Space ((Fv) w.val) 2
    exact ((S) w).t2Space
  let m : ∀ w, MeasurableSpace ((G) w) := fun _ => borel _
  let b : ∀ w, BorelSpace ((G) w) := fun _ => ⟨rfl⟩
  let h : ∀ w, (ν w).IsHaarMeasure := hν
  let F := fun w : W => kpCoverStandardTest ((σ) w.val) (ν w) ((U) w) ((hU) w) ((ϖ) w)
  refine kpJointFiniteSchwartz.word («G» := G) ν U hU F J l hs ?_
  let := C.topology
  intro w
  exact (C.traceLocalHomeomorph w.val ((S) w)).symm.continuous

end Langlands.KazhdanPatterson.KPTraceCoverData
