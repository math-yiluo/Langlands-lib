import Langlands.Stabilization.Ordinary.Spectral.LeviTransport
import Langlands.Stabilization.Ordinary.Spectral.OrbitInversion

/-! The two orders of spectral summation for the inner Levi rows. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open MeasureTheory Langlands.Global Langlands.TraceFormula.Ordinary
open Langlands.Stabilization.Geometric
open scoped Classical

namespace Langlands.Stabilization.Ordinary.Spectral

open LeviInputs.Level

universe d r p v z w u a b m

/-- Spectral data for one Levi on the inner side of the comparison.
The value at a stable label is computed by the row transform. -/
structure OrbitRows (F : Type) [Field F] [NumberField F] where
  system : LeviSystem F
  inputs : LeviInputs system
  level : inputs.Level
  [rep : ∀ M, MeasurableSpace (level.Rep.{0} M)]
  families : level.InducingFamilies.{0}
  levi : system.Levi
  Datum : Type d
  finiteDatum : Finite Datum
  weight : Datum → ℂ
  Φ : Datum → Type r
  Label : Type p
  [stableSpace : ∀ j, MeasurableSpace (Φ j)]
  [repSpace : MeasurableSpace Label]
  stable : ∀ j, OrbitMeasure.{v} families levi (Φ j)
  representations : OrbitMeasure.{z} families levi Label
  matrix : ∀ j, (stable j).Transfer representations
  coeff : ∀ j, Φ j → ℂ
  value : Label → ℂ

namespace OrbitRows

attribute [instance] stableSpace repSpace

variable {F : Type} [Field F] [NumberField F] (A : OrbitRows.{d,r,p,v,z} F)

def rows : SpectralRows.{d,r} :=
  letI := A.rep
  { data := {
      Datum := A.Datum
      finiteDatum := A.finiteDatum
      weight := A.weight
      Index := A.Φ
      coeff := A.coeff
      value := fun j => (A.matrix j).row A.value }
    μ := fun j => (A.stable j).measure }

def coefficient (π : A.Label) : ℂ :=
  letI := A.rep
  ∑ᶠ j, A.weight j * (A.matrix j).column (A.coeff j) π

def measure : Measure A.Label :=
  letI := A.rep
  A.representations.measure

def term : ℂ := ∫ π, A.coefficient π * A.value π ∂A.measure

def Estimate : Prop :=
  letI := A.rep
  ∀ j, (A.matrix j).Estimate (A.coeff j) A.value

namespace Estimate

variable {A} (h : A.Estimate)

include h in
theorem absolute : A.rows.Absolute A.rows.data.value := by
  let := A.rep
  have hi (j : A.Datum) := (h j).integrable.1
  exact hi

include h in
theorem integrable : Integrable (fun π => A.coefficient π * A.value π) A.measure := by
  let := A.rep
  let := A.finiteDatum
  let := Fintype.ofFinite A.Datum
  simp only [coefficient, finsum_eq_sum_of_fintype]
  exact OrbitMeasure.integrable_weighted A.representations Finset.univ A.weight A.Φ
    A.stable A.matrix A.coeff A.value (fun j _ => h j)

include h in
theorem inversion : A.rows.evaluate A.rows.data.value = A.term := by
  let := A.rep
  let := A.finiteDatum
  let := Fintype.ofFinite A.Datum
  simp only [SpectralRows.evaluate, rows, term, coefficient, finsum_eq_sum_of_fintype]
  exact OrbitMeasure.integral_weighted A.representations Finset.univ A.weight A.Φ
    A.stable A.matrix A.coeff A.value (fun j _ => h j)

end Estimate

/-- Comparison on the ordinary spectrum. Only the restriction of the
measure to ordinary labels is prescribed. -/
structure Restriction {X : Type*} [MeasurableSpace X] (μ : Measure X) (c I : X → ℂ) where
  embed : X → A.Label
  measurable : MeasurableEmbedding embed
  preserve : MeasurePreserving embed μ (A.measure.restrict (Set.range embed))
  inside : ∀ π, A.coefficient (embed π) = c π
  outside : ∀ π, π ∉ Set.range embed → A.coefficient π = 0
  weighted : ∀ π, A.value (embed π) = I π

namespace Restriction

variable {A} {X : Type*} [MeasurableSpace X] {μ : Measure X} {c I : X → ℂ}
    (T : A.Restriction μ c I)

include T in
theorem term_eq : A.term = ∫ π, c π * I π ∂μ := by
  unfold term
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := Set.range T.embed) (fun π hp => by rw [T.outside π hp, zero_mul])]
  rw [← T.preserve.integral_comp T.measurable]
  simp only [T.inside, T.weighted]

end Restriction
end OrbitRows

namespace UnitaryTuple

attribute [local instance] Langlands.TraceFormula.Ordinary.componentFintype

variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}
    {D : DiscreteSystem.{w} G} {L : D.Level} {I : InvariantTuple.{w,u,a} L} {t : ℝ}
    (U : UnitaryTuple.{w,u,a,b} I t) (f : L.Tests)
    {J : Type m} (q : J → ℂ) (A : J → OrbitRows.{d,r,p,v,z} F)

abbrev Proper (I : InvariantTuple.{w,u,a} L) (i : G.Index) :=
  {M : (I.levis i).Levi // M ≠ (I.levis i).ambient}

/-- Termwise identification for a quasisplit source with the ordinary
component expansions of the same tuple and at the same radius. -/
structure Identification where
  labels : (Σ i, Proper I i) ≃ J
  ratio : ∀ i M, q (labels ⟨i, M⟩) = (I.levis i).weight (I.levis i).ambient M.val
  ordinary :
    letI := U.measurable
    ∀ i M, (A (labels ⟨i, M⟩)).Restriction ((U.series i).families.spectralMeasure M.val)
      (spectralCoefficient (U.series i).outside M.val)
      (fun π => invariantCharacter (U.series i).ops M.val π (I.test i f))

namespace Identification

variable {U f q A} (T : U.Identification f q A)

include T in
theorem weighted : U.weighted f = ∑ᶠ j, q j * (A j).term := by
  let := U.measurable
  rw [← finsum_comp_equiv T.labels, finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  unfold UnitaryTuple.weighted
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold UnitaryExpansion.weighted
  rw [Finset.sum_subtype _ (fun M => show M ∈ Finset.univ.erase (I.levis i).ambient ↔
    M ≠ (I.levis i).ambient by simp)]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [T.ratio, (T.ordinary i M).term_eq]

end Identification
end UnitaryTuple

end Langlands.Stabilization.Ordinary.Spectral
