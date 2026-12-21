import Langlands.Covering.KazhdanPatterson.KPTraceProductCompression

/-! # The scalar left by isolation of an infinite spectral value -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson.KPTracePlace
open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula Langlands.Global Langlands.Automorphic
open ArchimedeanGL
variable {r n : ℕ} [NeZero n] {c : ℤ} {V W : Type} [Fintype V] [Fintype W]
  (P : V → KPTracePlace r n c) (L : ∀ v, (P v).Test → ℂ) (Q : V → Prop)
  (y : ∀ v, (P v).Test) (k : V)

/-- The traces have a common multiplier in addition to their natural multiplicities. -/
def ScaledProductComparison (z : ℂ) : Prop :=
  ∃ (I : Type) (m : I → ℕ) (a : I → ∀ v, (P v).Term), ∀ x, ProductTests P Q y k x →
    HasSum (fun i => (m i : ℂ) * (z * ∏ v, (P v).cover (a i v) (x v))) (∏ v, L v (x v))


theorem ScaledProductComparison.natural (d : ℕ) (h : ScaledProductComparison P L Q y k d) :
    ProductComparison P L Q y k := by
  obtain ⟨I,m,a,H⟩ := h
  refine ⟨I,fun i => m i * d,a,fun x hx => (H x hx).congr_fun ?_⟩
  intro i
  rw [Nat.cast_mul,mul_assoc]

end Langlands.KazhdanPatterson.KPTracePlace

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

theorem ProductCompressions.scaled {a b : ℝ}
    (hg : KPTraceLinearPowers S g a)
    (hs : KPTraceSymmetricProducts (kpLinearInfiniteRepresentation S) (kpLinearInfiniteOperator S (g 1)))
    (hu : C.CoverPowers α U b) (hl : l ≠ 0)
    (h : C.ProductCompressions A L q y k S g α U l s) :
    letI := C.topology
    ∀ [BorelSpace (P)] [IsHaarMeasure α], KPTracePlace.ScaledProductComparison A L q y k
      (s * (b : ℂ) / (l * (a : ℂ))) := by
  let := C.topology
  intro _ _
  obtain ⟨ν,hν,hfin,Z,I,X,hX,d,H⟩ := h
  obtain ⟨R,hR⟩ := hu.values C
  choose u m hm hv using fun i => hR hν (hX i)
  let Y₀ := {x // KPTracePlace.ProductTests A q y k x}
  let J := fun x : Y₀ => ∏ v, L v (x.val v)
  let B₀ := fun (x : Y₀) i => ∏ v, (A v).cover (d i v) (x.val v)
  have hsum (x : Y₀) (j : ℕ) : HasSum (fun i => (s * (b : ℂ) / l) * (B₀ x i * u i j))
      (J x * operatorTrace (kpLinearInfiniteOperator S (g (2*j+1)))) := by
    obtain ⟨T,F,hF,ht,hw⟩ := H x.val x.property j
    unfold CompressionSum at ht
    have h' := ht.mul_left l⁻¹
    rw [inv_mul_cancel_left₀ hl] at h'
    apply h'.congr_fun
    intro i
    rw [one_mul,hw i _ (hv i j F hF)]
    dsimp only [B₀]
    ring
  obtain ⟨z,_,hz⟩ := kpTraceSimplePowers (S := S) (g := g) (a := a) hg hs hm J B₀ _ hsum
  refine ⟨I,fun i => m i z,d,fun x hx => ?_⟩
  have he : s * (b : ℂ) / l / (a : ℂ) = s * (b : ℂ) / (l * (a : ℂ)) := by ring
  simp only [he] at hz
  exact hz ⟨x,hx⟩

end Langlands.KazhdanPatterson.KPTraceCoverData
