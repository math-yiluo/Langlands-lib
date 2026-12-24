import Langlands.TraceFormula.Ordinary.OrbitIntegral

/-! Paired orbit expansions over the same normalized relative twist spaces. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open MeasureTheory Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.Ordinary
open scoped Classical ENNReal

namespace Langlands.Stabilization.Ordinary.Spectral

open LeviInputs.Level

universe v w
variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)]

/-- A system of discrete labels and their induced twists at one Levi.
The target space may include labels outside the ordinary unitary spectrum. -/
structure OrbitMeasure (P : L.InducingFamilies.{0}) (N : S.Levi) (X : Type*) [MeasurableSpace X] where
  disc : S.Levi → Type v
  [countable : ∀ M, Countable (disc M)]
  branch : ∀ {M : S.Levi} (h : M ≤ N), disc M → L.RelativeTwists h → X
  measurable : ∀ {M : S.Levi} (h : M ≤ N) i, AEMeasurable (branch h i) (P.axis h)

namespace OrbitMeasure

attribute [instance] countable

variable {P : L.InducingFamilies.{0}} {M N : S.Levi} {X Y : Type*} [MeasurableSpace X]
  [MeasurableSpace Y] (R : OrbitMeasure.{v} P N X) (T : OrbitMeasure.{w} P N Y)

def induced (h : M ≤ N) : Measure X :=
  Measure.sum fun i : R.disc M => (P.axis h).map (R.branch h i)

def measure : Measure X :=
  ∑ M : S.Levi, if h : M ≤ N then S.measureWeight N M • R.induced h else 0

/-- Specialization to the ordinary classes with the original discrete indexing. -/
def ordinary (P : L.InducingFamilies.{0}) (N : S.Levi) : OrbitMeasure P N (L.Rep N) where
  disc M := P.disc M
  branch := P.branch
  measurable := P.measurable

@[simp] theorem measure_ordinary (P : L.InducingFamilies.{0}) (N : S.Levi) :
    (ordinary P N).measure = P.spectralMeasure N := rfl

private theorem bound {Z I : Type*} [MeasurableSpace Z] [Countable I]
    {μ : Measure Z} {u : I → Z → ℂ} (hi : ∀ i, Integrable (u i) μ)
    (hs : Summable fun i => ∫ z, ‖u i z‖ ∂μ) :
    (∫ z, ‖∑' i, u i z‖ ∂μ) ≤ ∑' i, ∫ z, ‖u i z‖ ∂μ := by
  have hp (i : I) : 0 ≤ ∫ z, ‖u i z‖ ∂μ := integral_nonneg fun _ => norm_nonneg _
  apply (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg hp)).mp
  rw [ofReal_integral_norm_eq_lintegral_enorm
    (KernelDiagonal.integrable_tsum_of_summable_integral_norm hi hs),
    ENNReal.ofReal_tsum_of_nonneg hp hs]
  calc
    _ ≤ ∫⁻ z, ∑' i, ‖u i z‖ₑ ∂μ := lintegral_mono fun _ => enorm_tsum_le_tsum_enorm
    _ = ∑' i, ∫⁻ z, ‖u i z‖ₑ ∂μ := lintegral_tsum fun i => (hi i).aestronglyMeasurable.enorm
    _ = _ := tsum_congr fun i => (ofReal_integral_norm_eq_lintegral_enorm (hi i)).symm

/-- At each inducing Levi the two integrands are respectively row and
column sums of the same absolutely integrable array. -/
structure Pairing (f : X → ℂ) (g : Y → ℂ) where
  left : StronglyMeasurable f
  right : StronglyMeasurable g
  term : ∀ {M : S.Levi} (h : M ≤ N), R.disc M × T.disc M → L.RelativeTwists h → ℂ
  integrable : ∀ {M : S.Levi} (h : M ≤ N) p, Integrable (term h p) (P.axis h)
  absolute : ∀ {M : S.Levi} (h : M ≤ N), Summable fun p => ∫ ξ, ‖term h p ξ‖ ∂P.axis h
  row : ∀ {M : S.Levi} (h : M ≤ N) i, ∀ᵐ ξ ∂P.axis h,
    f (R.branch h i ξ) = ∑' j, term h (i, j) ξ
  column : ∀ {M : S.Levi} (h : M ≤ N) j, ∀ᵐ ξ ∂P.axis h,
    g (T.branch h j ξ) = ∑' i, term h (i, j) ξ

namespace Pairing

variable {R T} {f : X → ℂ} {g : Y → ℂ} (H : R.Pairing T f g)

def flip : T.Pairing R g f where
  left := H.right
  right := H.left
  term h p := H.term h p.swap
  integrable h p := H.integrable h p.swap
  absolute h := (H.absolute h).prod_symm
  row := H.column
  column := H.row

include H in
theorem integrable_induced (h : M ≤ N) : Integrable f (R.induced h) := by
  rw [induced, integrable_sum_measure_iff]
  constructor
  · intro i
    rw [integrable_map_measure H.left.aestronglyMeasurable (R.measurable h i)]
    refine (KernelDiagonal.integrable_tsum_of_summable_integral_norm
      (fun j => H.integrable h (i, j)) ((H.absolute h).prod_factor i)).congr ?_
    filter_upwards [H.row h i] with ξ he using he.symm
  · apply Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      _ (H.absolute h).prod
    intro i
    rw [integral_map (R.measurable h i) H.left.norm.aestronglyMeasurable]
    refine le_trans (le_of_eq (integral_congr_ae ?_))
      (bound (fun j => H.integrable h (i, j)) ((H.absolute h).prod_factor i))
    filter_upwards [H.row h i] with ξ he using congrArg norm he

include H in
theorem integrable_left : Integrable f R.measure := by
  rw [measure, integrable_finsetSum_measure]
  intro M _
  split
  next h => exact (H.integrable_induced h).smul_measure (S.measureWeight_ne_top _ _)
  next => simp

theorem integral_induced (h : M ≤ N) :
    (∫ x, f x ∂R.induced h) = ∑' p, ∫ ξ, H.term h p ξ ∂P.axis h := by
  have hi := H.integrable_induced h
  have hs : Summable (fun p => ∫ ξ, H.term h p ξ ∂P.axis h) :=
    (H.absolute h).of_norm_bounded fun _ => norm_integral_le_integral_norm _
  unfold induced at hi ⊢
  rw [integral_sum_measure hi, hs.tsum_prod]
  refine tsum_congr fun i => ?_
  rw [integral_map (R.measurable h i) H.left.aestronglyMeasurable,
    integral_tsum_of_summable_integral_norm (fun j => H.integrable h (i, j))
      ((H.absolute h).prod_factor i)]
  exact integral_congr_ae (H.row h i)

include H in
theorem integral_eq : (∫ x, f x ∂R.measure) = ∫ y, g y ∂T.measure := by
  have hl := H.integrable_left
  have hr := H.flip.integrable_left
  unfold measure at hl hr ⊢
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp hl),
    integral_finsetSum_measure (integrable_finsetSum_measure.mp hr)]
  refine Finset.sum_congr rfl fun M _ => ?_
  by_cases h : M ≤ N
  · rw [dite_eq_left h, dite_eq_left h, integral_smul_measure, integral_smul_measure,
      H.integral_induced, H.flip.integral_induced]
    congr 1
    exact ((Equiv.prodComm (T.disc M) (R.disc M)).tsum_eq
      (fun p => ∫ ξ, H.term h p ξ ∂P.axis h)).symm
  · rw [dite_eq_right h, dite_eq_right h]
    simp

end Pairing
end OrbitMeasure
end Langlands.Stabilization.Ordinary.Spectral
