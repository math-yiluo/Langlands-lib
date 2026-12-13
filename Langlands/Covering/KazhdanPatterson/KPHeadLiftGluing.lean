import Langlands.Covering.KazhdanPatterson.KPHeadLiftData
import Langlands.Covering.KazhdanPatterson.KPHeadCharacters
import Langlands.Covering.KazhdanPatterson.KPLinearHeadLifts
import Langlands.Covering.KazhdanPatterson.KPSingletonHeadLift
import Langlands.Covering.KazhdanPatterson.KPSegmentEssentialSquareIntegrabilityProof
import Langlands.Covering.KazhdanPatterson.KPSegmentJacquetProof
import Langlands.Covering.KazhdanPatterson.KPSegmentSocleHeadProof
import Langlands.Covering.KazhdanPatterson.KPMultisegmentProductExistence
import Langlands.Tactic.KernelApplication

/-! # Identifying a lifted segment from a cut of its Jacquet module -/

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory MeasureTheory
open NormalizedTwoCocycle.Extension (inl projection)
open Langlands.Classification (HasScalarCharacter)
open AllFieldBZ.LocalFieldPackage.TopologicalData (Segment IsSegmentHead)

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

variable [NeZero n] [CharZero F] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)

include hH hψ

local notation "K₀" => fun s : ℕ => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
local notation "G₀" => fun s : ℕ => CentralTwoCocycle.pointwiseMul (K₀ s) (determinantTwist H c)

/-- If the heads of a terminal and initial subsegment lift to linear heads with scalar
character trivial on the roots of unity, the two lengths and the initial base identify
the linear head to which the full covering head lifts. -/
theorem kpHeadLift_of_cut (hFK : KPMetaplecticCorrespondenceStatement)
    (hJac : KPHeadMaximalJacquetLiftStatement) (hGL : AllFieldBZ.SegmentHeadSquareIntegrableStatement) :
    let T : (AllFieldBZ.LocalFieldPackage.ofField F).TopologicalData := LocalFieldData.ofInstances F
    ∀ (D : ∀ s, LocalSplitData (projection (G₀ s)))
      (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    KPProductCalculus hn hA K₀ H c D ε →
    ∀ (S : KPCuspidalSegment.{0, 0} hn hA K₀ H c D ε)
      (q : ℕ) (hq : 0 < q) (hlt : q < S.val.length),
    let S₁ := S.val.terminal q hlt
    let S₂ := S.val.initial q hq
    ∀ (Δ Δ₁ Δ₂ : Segment.{0, 0} T), Δ.base = Δ₂.base → Δ.length = Δ₁.length + Δ₂.length →
    ∀ (h : S.val.degree = Δ.degree) (h₁ : S₁.degree = Δ₁.degree) (h₂ : S₂.degree = Δ₂.degree)
      (π : SmoothRep.{0, 0, 0} ℂ (GeneralLinear Δ.degree F))
      (π₁ : SmoothRep.{0, 0, 0} ℂ (GeneralLinear Δ₁.degree F))
      (π₂ : SmoothRep.{0, 0, 0} ℂ (GeneralLinear Δ₂.degree F)) (ω₁ ω₂ : Fˣ →* ℂˣ),
      IsSegmentHead T Δ π →
      IsSegmentHead T Δ₁ π₁ → HasScalarCharacter π₁.representation GeneralLinear.scalar ω₁ →
      (∀ ζ : rootsOfUnity n F, ω₁ ζ = 1) →
      IsSegmentHead T Δ₂ π₂ → HasScalarCharacter π₂.representation GeneralLinear.scalar ω₂ →
      (∀ ζ : rootsOfUnity n F, ω₂ ζ = 1) →
    ∀ (χ₁ : Subgroup.center (G₀ S₁.degree).Extension →* ℂˣ)
      (χ₂ : Subgroup.center (G₀ S₂.degree).Extension →* ℂˣ)
      (L₁ : KPFamilyRep K₀ H c ε D S₁.degree) (L₂ : KPFamilyRep K₀ H c ε D S₂.degree),
      IsKPSegmentHead hn hA K₀ H c D ε S₁ χ₁ L₁ → IsKPSegmentHead hn hA K₀ H c D ε S₂ χ₂ L₂ →
      IsKPCharacterLift hn (K₀ S₁.degree) H c (D S₁.degree) ε
        (letI := (D S₁.degree).topology; L₁.obj.representation)
        (π₁.representation.comp (GeneralLinear.reindex (finCongr h₁)).toMonoidHom) →
      IsKPCharacterLift hn (K₀ S₂.degree) H c (D S₂.degree) ε
        (letI := (D S₂.degree).topology; L₂.obj.representation)
        (π₂.representation.comp (GeneralLinear.reindex (finCongr h₂)).toMonoidHom) →
    ∀ (χ : Subgroup.center (G₀ S.val.degree).Extension →* ℂˣ) (L : KPFamilyRep K₀ H c ε D S.val.degree),
      IsKPSegmentHead hn hA K₀ H c D ε S.val χ L →
      IsKPCharacterLift hn (K₀ S.val.degree) H c (D S.val.degree) ε
        (letI := (D S.val.degree).topology; L.obj.representation)
        (π.representation.comp (GeneralLinear.reindex (finCongr h)).toMonoidHom) := by
  intro T D ε hcalc S q hq hlt S₁ S₂ Δ Δ₁ Δ₂ hb hl h h₁ h₂ π π₁ π₂ ω₁ ω₂ hπ
    hπ₁ hω₁ ht₁ hπ₂ hω₂ ht₂ χ₁ χ₂ L₁ L₂ hL₁ hL₂ hl₁ hl₂ χ L hL
  let r := S.val.degree
  let := (D r).topology
  let := (D r).isTopologicalGroup
  let Q := (G₀ r).Extension ⧸ Subgroup.center (G₀ r).Extension
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  have hs : ∀ (μ : Measure Q) [μ.IsHaarMeasure], L.obj.IsEssentiallySquareIntegrableModuloCenter μ :=
    fun μ _ => kpSegmentEssentialSquareIntegrability F n hζ hn hA H hH c hc ψ hψ D ε S μ χ L hL
  note_term hχ := IsKPSegmentHead.hasCentralCharacter hn hA K₀ H c D ε hL
  note_term hi := hL.choose_spec.choose_spec.2.1
  note_term hv := exists_kpLinearHeadLift hζ hn hA H hH S.val.degree_pos c (hc r) (ψ r) (hψ r) (D r) ε L
      hFK hGL χ hi hs hχ
  let Δ' := hv.choose
  note_term hv := hv.choose_spec
  let h' := hv.choose
  note_term hv := hv.choose_spec
  let A := hv.choose
  note_term hv := hv.choose_spec
  let ωρ := hv.choose
  note_term hv := hv.choose_spec
  let π' := hv.choose
  note_term hv := hv.choose_spec
  let ω := hv.choose
  note_term hv := hv.choose_spec
  note_term ha := hv.1
  note_term hωρ := hv.2.1
  note_term hπ' := hv.2.2.1
  note_term hω := hv.2.2.2.1
  note_term ht := hv.2.2.2.2.1
  note_term hx := hv.2.2.2.2.2.1
  note_term hz := kpSocle_of_head hζ hn hA H hH c hc ψ hψ kpSegmentSocleHead D ε S χ L hL
  let Z := hz.choose
  note_term hZ := hz.choose_spec
  let m := (hcalc.mapData r S.val.degree_pos (S.val.terminalSplitShape q hq hlt)).choose
  note_term htens := (kpSegmentJacquet F n hζ hn hA H hH c hc ψ hψ D ε S.val S.property.1.1
    S.property.1.2 S.property.2 χ Z L hZ hL).2.2.2 q hq hlt χ₁ χ₂ L₁ L₂ hL₁ hL₂ m
  note_term hseg := (hJac F n hζ hn hA H hH c hc ψ hψ D ε Δ' A ha ωρ hωρ π' hπ' ω hω ht
    r h' L hi hs hx).2 Δ₁ Δ₂ π₁ π₂ ω₁ ω₂ hπ₁ hω₁ ht₁ hπ₂ hω₂ ht₂
    S₁.degree S₂.degree S₁.degree_pos S₂.degree_pos h₁ h₂
    ((Nat.add_comm _ _).trans (S.val.initial_degree_add_terminal_degree q hq hlt))
    L₁ L₂ hl₁.1 hl₂.1 hl₁ hl₂ χ m htens
  exact IsKPCharacterLift.of_head_data hGL Δ' Δ (hb.trans hseg.1) (hl.trans hseg.2.2) h' h π' π hπ' hπ hx

end Langlands.KazhdanPatterson
