import Langlands.Covering.KazhdanPatterson.KPTracePowerCompressions

/-! # Positive normalization of the finite comparison after spectral extraction -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

/-- The second complex number is a strictly positive real multiple of the first.
This relation includes the pair of zeroes. -/
def IsKPPositiveScale (p q : ℂ) : Prop := ∃ s : ℝ, 0 < s ∧ q = (s : ℂ) * p

namespace IsKPPositiveScale
variable {p q u v : ℂ}

theorem refl (p : ℂ) : IsKPPositiveScale p p := ⟨1, one_pos, by simp⟩

theorem symm (h : IsKPPositiveScale p q) : IsKPPositiveScale q p := by
  obtain ⟨s, hs, rfl⟩ := h
  refine ⟨s⁻¹, inv_pos.mpr hs, ?_⟩
  rw [Complex.ofReal_inv, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hs.ne')]

theorem trans (h : IsKPPositiveScale p q) (k : IsKPPositiveScale q u) : IsKPPositiveScale p u := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := k
  exact ⟨t * s, mul_pos ht hs, by rw [Complex.ofReal_mul, mul_assoc]⟩

theorem mul (h : IsKPPositiveScale p q) (k : IsKPPositiveScale u v) :
    IsKPPositiveScale (p * u) (q * v) := by
  obtain ⟨s, hs, rfl⟩ := h
  obtain ⟨t, ht, rfl⟩ := k
  exact ⟨s * t, mul_pos hs ht, by rw [Complex.ofReal_mul, mul_mul_mul_comm]⟩

theorem ofReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : IsKPPositiveScale a b :=
  ⟨b / a, div_pos hb ha, by rw [Complex.ofReal_div, div_mul_cancel₀ _
    (Complex.ofReal_ne_zero.mpr ha.ne')]⟩

theorem ne_zero (h : IsKPPositiveScale p q) (hp : p ≠ 0) : q ≠ 0 := by
  obtain ⟨s, hs, rfl⟩ := h
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne') hp

end IsKPPositiveScale

namespace KPTracePowerValues
variable {R : ℝ} {u : ℕ → ℂ} {m : ℂ → ℕ} {J : Type*} {v : J → ℕ → ℂ} {n : J → ℂ → ℕ}
  {X : Type*} {p q : ℂ}

/-- At each nonzero linear spectral value of positive multiplicity the weights
are precisely the covering multiplicities, with one positive real factor. -/
theorem extract_at (hu : KPTracePowerValues R u m)
    (hv : ∀ i, KPTracePowerValues R (v i) (n i)) {z : ℂ} (hz : z ≠ 0) (hm : m z ≠ 0)
    (hp : p ≠ 0) {s : ℝ} (hs : 0 < s) (hq : q = (s : ℂ) * p) (A : X → ℂ) (B : X → J → ℂ)
    (h : ∀ x j, HasSum (fun i => q * (B x i * v i j)) (p * (A x * u j))) :
    0 < s / (m z : ℝ) ∧ ∀ x, HasSum
      (fun i => (n i z : ℂ) * (((s / (m z : ℝ) : ℝ) : ℂ) * B x i)) (A x) := by
  have hm' : (m z : ℂ) ≠ 0 := by exact_mod_cast hm
  refine ⟨div_pos hs (by exact_mod_cast Nat.pos_of_ne_zero hm), fun x => ?_⟩
  have ht := hu.isolate hv (p * A x) (fun i => q * B x i)
    (fun j => by simpa only [mul_assoc] using h x j) z hz
  have hd := (ht.div_const p).div_const (m z : ℂ)
  rw [mul_assoc p, mul_div_cancel_left₀ _ hp, mul_div_cancel_right₀ _ hm'] at hd
  refine hd.congr_fun fun i => ?_
  rw [hq, Complex.ofReal_div, Complex.ofReal_natCast]
  field_simp

/-- Choose the same spectral value, weights and positive scale for all tests. -/
theorem extract_positive (hu : KPTracePowerValues R u m)
    (hv : ∀ i, KPTracePowerValues R (v i) (n i)) {k : ℕ} (hk : u k ≠ 0)
    (hp : p ≠ 0) (hq : IsKPPositiveScale p q) (A : X → ℂ) (B : X → J → ℂ)
    (h : ∀ x j, HasSum (fun i => q * (B x i * v i j)) (p * (A x * u j))) :
    ∃ (d : ℝ) (r : J → ℕ), 0 < d ∧
      ∀ x, HasSum (fun i => (r i : ℂ) * ((d : ℂ) * B x i)) (A x) := by
  obtain ⟨z, hz, hm⟩ := hu.exists_ne_zero hk
  obtain ⟨s, hs, hq⟩ := hq
  exact ⟨s / m z, fun i => n i z, hu.extract_at hv hz hm hp hs hq A B h⟩

end KPTracePowerValues
end Langlands.KazhdanPatterson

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
namespace PowerCompressions
variable {C α S g U hν 𝓑 X hX A B p q}

/-- Simultaneous extraction of positive real scale and natural multiplicities. -/
theorem extract_positive [IsFiniteMeasure ν] [BorelSpace (∀ i : ↥(kpArchimedeanPlaces K),
      (C.datum.localCocycle i.val).Extension)] [IsHaarMeasure α]
    (h : C.PowerCompressions α S g U hν 𝓑 X hX A B p q) {a b : ℝ}
    (hl : KPTraceLinearPowers S g a) (hc : C.CoverPowers α U b) (hp : p ≠ 0) (hq : IsKPPositiveScale p q) :
    ∃ (d : ℝ) (m : J → ℕ), 0 < d ∧
      ∀ t, HasSum (fun i => (m i : ℂ) * ((d : ℂ) * B t i)) (A t) := by
  obtain ⟨u,m,hu,hn,he⟩ := hl.values
  obtain ⟨R,hr⟩ := hc.values C
  choose v l hv hv' using fun i => hr hν (hX i)
  have ha := mul_ne_zero hp (Complex.ofReal_ne_zero.mpr hl.1.1.ne')
  apply (hu.mono (le_max_left _ R)).extract_positive (fun i => (hv i).mono (le_max_right _ _))
    hn ha (hq.mul (IsKPPositiveScale.ofReal hl.1.1 (hc.pos C))) A B
  intro t k
  obtain ⟨F,T,hF,hs,hT⟩ := h t k
  unfold CompressionSum at hs
  rw [he k, mul_left_comm (A t) (a : ℂ), ← mul_assoc p] at hs
  refine hs.congr_fun fun i => ?_
  rw [one_mul, hT i (hv' i k F hF)]
  ring

end PowerCompressions
end Langlands.KazhdanPatterson.KPTraceCoverData
