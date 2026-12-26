import Langlands.Stabilization.Ordinary.Spectral.OrbitRows

/-! Inversion on the inducing measure of a single proper Levi. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

open MeasureTheory Langlands.TraceFormula.Ordinary
open scoped Classical

namespace Langlands.Stabilization.Ordinary.Spectral

open LeviInputs.Level

universe d r p v z w u a b m

namespace OrbitMeasure.Pairing

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
    {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)]
    {P : L.InducingFamilies.{0}} {M N : S.Levi}
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {R : OrbitMeasure.{v} P N X} {T : OrbitMeasure.{z} P N Y} {f : X → ℂ} {g : Y → ℂ}
    (H : R.Pairing T f g)

include H in
theorem induced_eq (h : M ≤ N) :
    (∫ x, f x ∂R.induced h) = ∫ y, g y ∂T.induced h := by
  rw [H.integral_induced, H.flip.integral_induced]
  exact ((Equiv.prodComm (T.disc M) (R.disc M)).tsum_eq
    (fun t => ∫ ξ, H.term h t ξ ∂P.axis h)).symm

end OrbitMeasure.Pairing

variable {F : Type} [Field F] [NumberField F]

/-- Retain only the measure induced from `source`. The outer Levi
sum supplies the Weyl weight. -/
structure InducedRows (F : Type) [Field F] [NumberField F] where
  base : OrbitRows.{d,r,p,v,z} F
  source : base.system.Levi
  le : source ≤ base.levi

namespace InducedRows

variable (A : InducedRows.{d,r,p,v,z} F)

def rows : SpectralRows.{d,r} :=
  letI := A.base.rep
  letI := A.base.stableSpace
  { data := A.base.rows.data
    measurable := A.base.stableSpace
    μ := fun j : A.base.Datum => (A.base.stable j).induced A.le }

def measure : Measure A.base.Label :=
  letI := A.base.rep
  A.base.representations.induced A.le

def integrand (π : A.base.Label) : ℂ := A.base.coefficient π * A.base.value π

def term : ℂ := ∫ π, A.integrand π ∂A.measure

abbrev Label :=
  letI := A.base.rep
  A.base.representations.disc A.source

abbrev Axis := A.base.level.RelativeTwists A.le

def axis : Measure A.Axis :=
  letI := A.base.rep
  A.base.families.axis A.le

def atTwist (σ : A.Label) (ξ : A.Axis) : ℂ :=
  letI := A.base.rep
  A.integrand (A.base.representations.branch A.le σ ξ)

def branchTerm (σ : A.Label) : ℂ := ∫ ξ, A.atTwist σ ξ ∂A.axis

variable {A} (h : A.base.Estimate)

include h

theorem absolute : A.rows.Absolute A.rows.data.value := by
  let := A.base.rep
  let := A.base.stableSpace
  exact fun j : A.base.Datum => (h j).pairing.integrable_induced A.le

theorem integrable : Integrable A.integrand A.measure := by
  let := A.base.rep
  let := A.base.stableSpace
  let := A.base.finiteDatum
  let := Fintype.ofFinite A.base.Datum
  unfold integrand
  simp only [OrbitRows.coefficient, finsum_eq_sum_of_fintype, Finset.sum_mul, mul_assoc]
  exact integrable_finsetSum _ fun j _ =>
    ((h j).pairing.flip.integrable_induced A.le).const_mul (A.base.weight j)

theorem inversion : A.rows.evaluate A.rows.data.value = A.term := by
  let := A.base.rep
  let := A.base.stableSpace
  let := A.base.finiteDatum
  let := Fintype.ofFinite A.base.Datum
  simp only [SpectralRows.evaluate, rows, OrbitRows.rows, term, integrand, measure,
    OrbitRows.coefficient, finsum_eq_sum_of_fintype, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum Finset.univ fun j _ =>
    ((h j).pairing.flip.integrable_induced A.le).const_mul (A.base.weight j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  exact congrArg (A.base.weight j * ·) ((h j).pairing.induced_eq A.le)

theorem hasSum : HasSum A.branchTerm A.term := by
  let := A.base.rep
  have hi := integrable h
  unfold measure OrbitMeasure.induced at hi
  refine (hasSum_integral_measure hi).congr_fun fun σ => ?_
  rw [integral_map (A.base.representations.measurable A.le σ)
    ((integrable_sum_measure_iff.mp hi).1 σ).aestronglyMeasurable]
  rfl

omit h

/-- Identification of a branch integral, allowing a change of
coordinates on the relative twists. -/
structure Branch (A : InducedRows.{d,r,p,v,z} F) (σ : A.Label)
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (g : X → ℂ) where
  change : X ≃ᵐ A.Axis
  preserves : MeasurePreserving change μ A.axis
  same : ∀ᵐ ξ ∂μ, A.atTwist σ (change ξ) = g ξ

theorem Branch.integral {σ : A.Label} {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {g : X → ℂ} (T : A.Branch σ μ g) :
    A.branchTerm σ = ∫ ξ, g ξ ∂μ := by
  unfold branchTerm
  rw [← T.preserves.integral_comp T.change.measurableEmbedding, integral_congr_ae T.same]

end InducedRows

namespace UnitaryExpansion

variable {S : LeviSystem F} {B : LeviInputs S} {L : B.Level}
    [∀ M, MeasurableSpace (L.Rep.{0} M)] {Q : B.Spectra.{u}} {t : ℝ}
    (E : UnitaryExpansion.{w,u,a} L Q t) (f : L.Tests S.ambient)
    (M : S.Levi) (A : InducedRows.{d,r,p,v,z} F)

/-- The ordinary spherical labels inside the larger set of discrete pairs. -/
structure Branches where
  le : M ≤ S.ambient
  labels : E.labels.Spherical M ↪ A.Label
  branch : ∀ σ, A.Branch (labels σ) (E.families.axis le) (fun ξ =>
    E.outside.term le σ ξ *
      E.ops.weighted S.ambient S.ambient le_rfl
        (E.families.branch le (E.labels.inside M σ) ξ) f)
  extra : ∀ σ, σ ∉ Set.range labels → ∀ᵐ ξ ∂A.axis, A.atTwist σ ξ = 0

namespace Branches

variable {E f M A} (T : E.Branches f M A)

theorem branch_eq (σ : E.labels.Spherical M) :
    A.branchTerm (T.labels σ) = E.outside.splitTerm E.ops S.ambient M f S.ambient σ := by
  rw [OutsideData.splitTerm, dite_eq_left T.le, dite_eq_left le_rfl]
  exact (T.branch σ).integral

include T in
theorem pair_eq (h : A.base.Estimate) :
    IntertwiningComparison.pairIntegral E.outside E.ops f M S.ambient = A.term := by
  have hsum : HasSum (A.branchTerm ∘ T.labels)
      (IntertwiningComparison.pairIntegral E.outside E.ops f M S.ambient) :=
    (E.induced_hasSum M f).congr_fun fun σ => T.branch_eq σ
  have he : HasSum A.branchTerm
      (IntertwiningComparison.pairIntegral E.outside E.ops f M S.ambient) := by
    refine (T.labels.injective.hasSum_iff ?_).mp hsum
    intro σ hσ
    exact integral_eq_zero_of_ae (T.extra σ hσ)
  exact he.unique (InducedRows.hasSum h)

end Branches
end UnitaryExpansion

namespace UnitaryTuple

open Langlands.Global Langlands.Stabilization.Geometric
attribute [local instance] Langlands.TraceFormula.Ordinary.componentFintype

variable {G : GlobalKGroup F} {D : DiscreteSystem.{w} G} {L : D.Level}
    {I : InvariantTuple.{w,u,a} L} {t : ℝ} (U : UnitaryTuple.{w,u,a,b} I t) (f : L.Tests)
    {J : Type m} (q : J → ℂ) (A : J → InducedRows.{d,r,p,v,z} F)

/-- The disjoint union of the proper Levis of the components, with the
ordinary comparisons on their spherical branches. -/
structure Inducing where
  labels : (Σ i, Proper I i) ≃ J
  ratio : ∀ i M, q (labels ⟨i, M⟩) = (I.levis i).weight (I.levis i).ambient M.val
  ordinary :
    letI := U.measurable
    ∀ i M, (U.series i).Branches (I.test i f) M.val (A (labels ⟨i, M⟩))

namespace Inducing

variable {U f q A} (T : U.Inducing f q A)

include T in
theorem induced (h : ∀ j, (A j).base.Estimate) :
    U.induced f = ∑ᶠ j, q j * (A j).term := by
  let := U.measurable
  rw [← finsum_comp_equiv T.labels, finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  unfold UnitaryTuple.induced
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold UnitaryExpansion.induced
  rw [Finset.sum_subtype _ (fun M => show M ∈ Finset.univ.erase (I.levis i).ambient ↔
    M ≠ (I.levis i).ambient by simp)]
  refine Finset.sum_congr rfl fun M _ => ?_
  rw [T.ratio, (T.ordinary i M).pair_eq (h _)]

end Inducing
end UnitaryTuple
end Langlands.Stabilization.Ordinary.Spectral
