import Langlands.Stabilization.Ordinary.Spectral.OrbitMeasure

/-! Moving a transfer matrix across the orbit integrals. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open MeasureTheory Langlands.TraceFormula.Ordinary
open scoped Classical

namespace Langlands.Stabilization.Ordinary.Spectral.OrbitMeasure

open LeviInputs.Level

universe v w
variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {N : S.Levi} {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  (R : OrbitMeasure.{v} P N X) (T : OrbitMeasure.{w} P N Y)

/-- A matrix indexed by stable labels and representation labels. The
support conditions concern simultaneous twists on each inducing Levi. -/
structure Transfer where
  factor : X → Y → ℂ
  discrete : ∀ M, R.disc M → T.disc M → ℂ
  regular : ∀ {M : S.Levi} (h : M ≤ N), ∀ᵐ ξ ∂P.axis h,
    Function.Injective (fun i => R.branch h i ξ) ∧
    Function.Injective (fun j => T.branch h j ξ) ∧
    (∀ i π, π ∉ Set.range (fun j => T.branch h j ξ) → factor (R.branch h i ξ) π = 0) ∧
    (∀ j φ, φ ∉ Set.range (fun i => R.branch h i ξ) → factor φ (T.branch h j ξ) = 0) ∧
    ∀ i j, factor (R.branch h i ξ) (T.branch h j ξ) = discrete M i j

namespace Transfer

variable {R T} (D : R.Transfer T) (b : X → ℂ) (I : Y → ℂ)

/-- The row transform in (6.6). -/
def row (φ : X) : ℂ := ∑' π, D.factor φ π * I π

/-- The column transform occurring in (7.7). -/
def column (π : Y) : ℂ := ∑' φ, b φ * D.factor φ π

/-- The common summand on the relative twist space. -/
def entry {M : S.Levi} (h : M ≤ N) (p : R.disc M × T.disc M) (ξ : L.RelativeTwists h) : ℂ :=
  b (R.branch h p.1 ξ) * D.discrete M p.1 p.2 * I (T.branch h p.2 ξ)

structure Estimate : Prop where
  rows : ∀ φ, Summable fun π => D.factor φ π * I π
  columns : ∀ π, Summable fun φ => b φ * D.factor φ π
  left : StronglyMeasurable (fun φ => b φ * D.row I φ)
  right : StronglyMeasurable (fun π => D.column b π * I π)
  entry_integrable : ∀ {M : S.Levi} (h : M ≤ N) p, Integrable (D.entry b I h p) (P.axis h)
  absolute : ∀ {M : S.Levi} (h : M ≤ N), Summable fun p => ∫ ξ, ‖D.entry b I h p ξ‖ ∂P.axis h

namespace Estimate

variable {D b I} (H : D.Estimate b I) {M : S.Levi}

include H in
theorem row_ae (h : M ≤ N) (i : R.disc M) :
    ∀ᵐ ξ ∂P.axis h, b (R.branch h i ξ) * D.row I (R.branch h i ξ) =
      ∑' j, D.entry b I h (i, j) ξ := by
  filter_upwards [D.regular h] with ξ hξ
  obtain ⟨_, inj, off, _, twist⟩ := hξ
  have he : HasSum ((fun π => D.factor (R.branch h i ξ) π * I π) ∘ (fun j => T.branch h j ξ))
      (D.row I (R.branch h i ξ)) := by
    exact (inj.hasSum_iff (fun π hn => by rw [off i π hn, zero_mul])).mpr (H.rows _).hasSum
  rw [← he.tsum_eq, ← tsum_mul_left]
  refine tsum_congr fun j => ?_
  simp only [Function.comp_apply, entry, twist, mul_assoc]

include H in
theorem column_ae (h : M ≤ N) (j : T.disc M) :
    ∀ᵐ ξ ∂P.axis h, D.column b (T.branch h j ξ) * I (T.branch h j ξ) =
      ∑' i, D.entry b I h (i, j) ξ := by
  filter_upwards [D.regular h] with ξ hξ
  obtain ⟨inj, _, _, off, twist⟩ := hξ
  have he : HasSum ((fun φ => b φ * D.factor φ (T.branch h j ξ)) ∘ (fun i => R.branch h i ξ))
      (D.column b (T.branch h j ξ)) := by
    exact (inj.hasSum_iff (fun φ hn => by rw [off j φ hn, mul_zero])).mpr (H.columns _).hasSum
  rw [← he.tsum_eq, ← tsum_mul_right]
  refine tsum_congr fun i => ?_
  simp only [Function.comp_apply, entry, twist]

def pairing : R.Pairing T (fun φ => b φ * D.row I φ) (fun π => D.column b π * I π) where
  left := H.left
  right := H.right
  term := D.entry b I
  integrable := H.entry_integrable
  absolute := H.absolute
  row := H.row_ae
  column := H.column_ae

include H in
theorem integral_eq : (∫ φ, b φ * D.row I φ ∂R.measure) =
    ∫ π, D.column b π * I π ∂T.measure := H.pairing.integral_eq

include H in
theorem integrable : Integrable (fun φ => b φ * D.row I φ) R.measure ∧
    Integrable (fun π => D.column b π * I π) T.measure :=
  ⟨H.pairing.integrable_left, H.pairing.flip.integrable_left⟩

end Estimate
end Transfer

/-- Summing the inversion formula over finitely many auxiliary classes
with their global coefficients. -/
theorem integral_weighted {C : Type*} (s : Finset C) (weight : C → ℂ)
    (Q : C → Type*) [∀ c, MeasurableSpace (Q c)] (A : ∀ c, OrbitMeasure.{v} P N (Q c))
    (D : ∀ c, (A c).Transfer T) (b : ∀ c, Q c → ℂ) (I : Y → ℂ)
    (H : ∀ c ∈ s, (D c).Estimate (b c) I) :
    (∑ c ∈ s, weight c * ∫ φ, b c φ * (D c).row I φ ∂(A c).measure) =
      ∫ π, (∑ c ∈ s, weight c * (D c).column (b c) π) * I π ∂T.measure := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum s (fun c hc => (H c hc).integrable.2.const_mul (weight c))]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [integral_const_mul, (H c hc).integral_eq]

theorem integrable_weighted {C : Type*} (s : Finset C) (weight : C → ℂ)
    (Q : C → Type*) [∀ c, MeasurableSpace (Q c)] (A : ∀ c, OrbitMeasure.{v} P N (Q c))
    (D : ∀ c, (A c).Transfer T) (b : ∀ c, Q c → ℂ) (I : Y → ℂ)
    (H : ∀ c ∈ s, (D c).Estimate (b c) I) :
    Integrable (fun π => (∑ c ∈ s, weight c * (D c).column (b c) π) * I π) T.measure := by
  simp only [Finset.sum_mul, mul_assoc]
  exact integrable_finsetSum s (fun c hc => (H c hc).integrable.2.const_mul (weight c))

end Langlands.Stabilization.Ordinary.Spectral.OrbitMeasure
