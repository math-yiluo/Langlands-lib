import Langlands.Covering.KazhdanPatterson.KPTraceProductFamily
import Langlands.Covering.KazhdanPatterson.KPTraceComplexCoverPowers
import Langlands.Covering.KazhdanPatterson.KPTraceTensorIsolation

/-! # From compression traces of odd powers to a finite product comparison -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory _root_.MeasureTheory.Measure Langlands.Global NumberField KTheory
open Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.TraceFormula Langlands.Automorphic
open ArchimedeanGL KPArchRadial KPArchRadial.ComplexPlace
open scoped KPTracePlace NNReal
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
local notation "D" => C.datum
local notation "B" => fun i => NormalizedTwoCocycle.Extension ((D).localCocycle i)
local notation "P" => ∀ i : ↥(kpArchimedeanPlaces K), (B) i.val
local notation "Q" => KPAutomorphicQuotient D C.rationalLift
local notation "Y" => KTheory.NumberFieldPlace K
local notation "W" => NumberField.InfinitePlace K
variable [Fintype ↥(kpArchimedeanPlaces K)] [MeasurableSpace (∀ i : ↥(kpArchimedeanPlaces K), (C.datum.localCocycle i.val).Extension)]
  {V : Type} [Fintype V] (A : V → KPTracePlace r n c) (L : ∀ v, (A v).Test → ℂ)
  (q : V → Prop) (y : ∀ v, (A v).Test) (k : V)
  (S : KPLinearIndex K r) (g : ℕ → SmoothCompactKernel K (r+1))
  (α : Measure (∀ i : ↥(kpArchimedeanPlaces K), (C.datum.localCocycle i.val).Extension))
  (U : ℕ → ∀ w, (C.datum.localCocycle w).Extension → ℂ) (l s : ℂ)

/-- One fixed collection of genuine summands suffices for all the odd powers
and all allowed finite tests. `l` and `s` are the two trace weight factors. -/
def ProductCompressions : Prop :=
  letI := C.topology
  ∃ (ν : Measure Q) (hν : IsKPQuotientRightInvariant D C.rationalLift ν) (_ : IsFiniteMeasure ν)
    (Z : Set (Submodule ℂ (Lp ℂ 2 ν))) (I : Type) (X : I → Submodule ℂ (Lp ℂ 2 ν))
    (hX : ∀ i, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val (X i))
    (d : I → ∀ v, (A v).Term),
    ∀ x, KPTracePlace.ProductTests A q y k x → ∀ j : ℕ,
    ∃ (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) (F : ∀ w : Y, (B) w → ℂ),
      (∀ w : W, F (.inr w) = U (2*j+1) (.inr w)) ∧
      CompressionSum Z X T 1 (l * ((∏ v, L v (x v)) * operatorTrace (kpLinearInfiniteOperator S (g (2*j+1))))) ∧
      ∀ i z, C.ArchBlockValue α hν (hX i) F z →
        kpDiscreteTraceWeight Z T (X i) = s * ((∏ v, (A v).cover (d i v) (x v)) * z)

theorem ProductCompressions.comparison {a b : ℝ}
    (hg : KPTraceLinearPowers S g a)
    (hs : KPTraceSymmetricProducts (kpLinearInfiniteRepresentation S) (kpLinearInfiniteOperator S (g 1)))
    (hu : C.CoverPowers α U b) (hl : l ≠ 0) (he : l * (a : ℂ) = s * (b : ℂ))
    (h : C.ProductCompressions A L q y k S g α U l s) :
    letI := C.topology
    ∀ [BorelSpace (P)] [IsHaarMeasure α], KPTracePlace.ProductComparison A L q y k := by
  let := C.topology
  intro _ _
  obtain ⟨ν,hν,hfin,Z,I,X,hX,d,H⟩ := h
  obtain ⟨R,hR⟩ := hu.values C
  choose u m hm hv using fun i => hR hν (hX i)
  apply KPTracePlace.ProductComparison.of_powers A L q y k hg hs d hm
  intro x hx j
  obtain ⟨T,F,hF,ht,hw⟩ := H x hx j
  unfold CompressionSum at ht
  have h' := ht.mul_left l⁻¹
  rw [inv_mul_cancel_left₀ hl] at h'
  apply h'.congr_fun
  intro i
  rw [one_mul, hw i _ (hv i j F hF)]
  symm
  calc
    _ = (l⁻¹ * (s * (b : ℂ))) * ((∏ v, (A v).cover (d i v) (x v)) * u i j) := by ring
    _ = _ := by rw [← he,inv_mul_cancel_left₀ hl]

section Radial
variable [IsTotallyComplex K] [MeasurableSpace (GeneralLinear (r+1) ℂ)]
  [BorelSpace (GeneralLinear (r+1) ℂ)] (μ : Measure (GeneralLinear (r+1) ℂ)) [IsHaarMeasure μ]
  (R : NumberField.InfinitePlace K → ℝ) (β : NumberField.InfinitePlace K → ℝ≥0)

/-- The reference family is used only on infinite places. -/
def radialCoverFamily (j : ℕ) : ∀ w : Y, (B) w → ℂ
  | .inl _ => 0
  | .inr v => (β v : ℂ) • coverPower (IsTotallyComplex.isComplex v) C μ (R v) j

omit [CompactSpace (AdeleQuotient K)] in
theorem radialCoverPowers (hβ : ∀ v, 0 < β v) :
    letI := C.topology
    letI := C.group
    ∀ [∀ w : Y, MeasurableSpace ((B) w)] [∀ w : Y, BorelSpace ((B) w)] [BorelSpace (P)],
    ∃ (γ : Measure (P)) (b : ℝ), IsHaarMeasure γ ∧ C.CoverPowers γ (C.radialCoverFamily μ R β) b := by
  let := C.topology
  let := C.group
  intro _ _ _
  exact C.complexCoverPowers μ (C.radialCoverFamily μ R β) R (fun v => (β v : ℝ))
    (fun v => hβ v) (fun _ _ _ => rfl)
end Radial

#check ProductCompressions
end Langlands.KazhdanPatterson.KPTraceCoverData
