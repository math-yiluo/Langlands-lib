import Langlands.Covering.KazhdanPatterson.KPTraceLinearPowers
import Langlands.Covering.KazhdanPatterson.KPTraceCoverPowers
import Langlands.Covering.KazhdanPatterson.KPTraceTensorIsolation

/-! # Removing the infinite factors from a family of compression sums -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 8192
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory _root_.MeasureTheory.Measure Langlands.Global NumberField KTheory
open Langlands.Automorphic Langlands.Analysis.OperatorIdeals ArchimedeanGL
open scoped Classical
attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
private local instance (i : KTheory.NumberFieldPlace K) :
    TopologicalSpace (C.datum.localCocycle i).Extension := C.topology i
variable [Fintype ↥(kpArchimedeanPlaces K)]
  [MeasurableSpace (∀ i : ↥(kpArchimedeanPlaces K), (C.datum.localCocycle i.val).Extension)]
  (α : Measure (∀ i : ↥(kpArchimedeanPlaces K), (C.datum.localCocycle i.val).Extension))
  (S : KPLinearIndex K r) (g : ℕ → SmoothCompactKernel K (r+1))
  (U : ℕ → ∀ i, (C.datum.localCocycle i).Extension → ℂ)
  {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
  (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν)
  {I : Type*} {J : Type} (𝓑 : Set (Submodule ℂ (Lp ℂ 2 ν))) (X : J → Submodule ℂ (Lp ℂ 2 ν))
  (hX : ∀ i, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val (X i))
  (A : I → ℂ) (B : I → J → ℂ) (p q : ℂ)

/-- A common comparison of compression sums with the infinite factors still
present. The scalar normalizations and index set are fixed across all tests. -/
def PowerCompressions : Prop :=
  ∀ (t : I) (k : ℕ), ∃ (F : ∀ i, (C.datum.localCocycle i).Extension → ℂ)
    (T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν),
    (∀ w : NumberField.InfinitePlace K, F (.inr w) = U (2*k+1) (.inr w)) ∧
    CompressionSum 𝓑 X T 1 (p * (A t * operatorTrace (kpLinearInfiniteOperator S (g (2*k+1))))) ∧
    ∀ i {z : ℂ}, C.ArchBlockValue α hν (hX i) F z →
      kpDiscreteTraceWeight 𝓑 T (X i) = q * (B t i * z)

namespace PowerCompressions
variable {C α S g U hν 𝓑 X hX A B p q}

/-- Simultaneous extraction of finite coefficients with natural multiplicities. -/
theorem extract [IsFiniteMeasure ν] [BorelSpace (∀ i : ↥(kpArchimedeanPlaces K),
      (C.datum.localCocycle i.val).Extension)] [IsHaarMeasure α]
    (h : C.PowerCompressions α S g U hν 𝓑 X hX A B p q) {a b : ℝ}
    (hl : KPTraceLinearPowers S g a) (hc : C.CoverPowers α U b) (hp : p ≠ 0) (hq : q ≠ 0) :
    ∃ (d : ℂ) (m : J → ℕ), d ≠ 0 ∧
      ∀ t, HasSum (fun i => (m i : ℂ) * (d * B t i)) (A t) := by
  obtain ⟨u,m,hu,hn,he⟩ := hl.values
  obtain ⟨R,hr⟩ := hc.values C
  choose v l hv hv' using fun i => hr hν (hX i)
  have ha := mul_ne_zero hp (Complex.ofReal_ne_zero.mpr hl.1.1.ne')
  have hb := mul_ne_zero hq (Complex.ofReal_ne_zero.mpr (hc.pos C).ne')
  apply (hu.mono (le_max_left _ R)).extract (fun i => (hv i).mono (le_max_right _ _)) hn ha hb A B
  intro t k
  obtain ⟨F,T,hF,hs,hT⟩ := h t k
  unfold CompressionSum at hs
  rw [he k, mul_left_comm (A t) (a : ℂ), ← mul_assoc p] at hs
  refine hs.congr_fun fun i => ?_
  rw [one_mul, hT i (hv' i k F hF)]
  ring

end PowerCompressions
end Langlands.KazhdanPatterson.KPTraceCoverData
