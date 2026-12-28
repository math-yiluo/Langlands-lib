import Langlands.Stabilization.Geometric.LeviBasisRatio

/-! Normalizing a product of orbital measures by a single mass. -/

noncomputable section
set_option autoImplicit false

open Langlands.Global Langlands.TraceFormula MeasureTheory
open scoped Classical NNReal ENNReal

universe u
namespace Langlands.Stabilization.Geometric
open GeometricTests OrbitalLift Descent

namespace OrbitalLift

section Scale
variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    {x : H} (m n : QuotientMeasure x)

/-- A mass comparison on one set of finite, positive reference mass. -/
def MassRatio (m n : QuotientMeasure x) (t : ℝ≥0) : Prop :=
  ∃ U : Set (OrbitSpace x), n.ν U ≠ 0 ∧ n.ν U ≠ ∞ ∧ m.ν U = (t : ℝ≥0∞) * n.ν U

theorem MassRatio.measure {t : ℝ≥0} (h : MassRatio m n t) : m.ν = t • n.ν := by
  obtain ⟨U,h₀,h₁,he⟩ := h
  rw [orbitalScale_spec m n,Measure.smul_apply] at he
  have hs : (orbitalScale m n : ℝ≥0∞) = t := (ENNReal.mul_left_inj h₀ h₁).mp he
  exact (orbitalScale_spec m n).trans (congrArg (· • n.ν) (ENNReal.coe_injective hs))

/-- Complex unit corresponding to the positive quotient measure scale. -/
def scaleUnit : ℂˣ :=
  Units.mk0 (↑(orbitalScale m n) : ℂ) (by exact_mod_cast orbitalScale_ne_zero m n)

end Scale

private theorem pi_scale {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ ν : ∀ i, Measure (α i))
    [∀ i, SigmaFinite (μ i)] [∀ i, SigmaFinite (ν i)]
    (b : ι → ℝ≥0) (hb : ∀ i, μ i = b i • ν i) :
    Measure.pi μ = (∏ i, b i) • Measure.pi ν := by
  apply Measure.pi_eq
  intro s _
  rw [Measure.smul_apply, Measure.pi_pi]
  have hc (S : Finset ι) : ((∏ i ∈ S, b i : ℝ≥0) : ℝ≥0∞) = ∏ i ∈ S, (b i : ℝ≥0∞) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert i S hi h => rw [Finset.prod_insert hi, Finset.prod_insert hi, ENNReal.coe_mul, h]
  change (↑(∏ i, b i) : ℝ≥0∞) * _ = _
  rw [hc, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [hb,Measure.smul_apply]
  rfl

open Ordinary.RationalTest
open scoped CategoryTheory.MonObj
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact component_secondCountable place_secondCountable place_locallyCompact partTopology orbitMeasurableSpace
  orbitBorelSpace orbitSnd orbitLC orbitT2

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {j : M.Indices V}
    (hV : ∀ w : InfinitePlace F, Sum.inl w ∈ V) (x : W.domain V j)
    (m n : ∀ i : V, QuotientMeasure (x.val i))

theorem productMeasure_scale :
    (productMeasure hV x m).ν =
      (∏ i, orbitalScale (m i) (n i)) • (productMeasure hV x n).ν := by
  have hm : ∀ i, (m i).ν.Regular := fun i => (m i).regular
  have hn : ∀ i, (n i).ν.Regular := fun i => (n i).regular
  have hσ : ∀ i, SigmaFinite (m i).ν := fun i => inferInstance
  have hτ : ∀ i, SigmaFinite (n i).ν := fun i => inferInstance
  let e := (orbitProduct hV x).symm
  change (Measure.pi fun i => (m i).ν).map e = _ • (Measure.pi fun i => (n i).ν).map e
  rw [pi_scale (fun i => (m i).ν) (fun i => (n i).ν)
    (fun i => orbitalScale (m i) (n i)) (fun i => orbitalScale_spec (m i) (n i)),
    Measure.map_smul _ e.measurable.aemeasurable]

end OrbitalLift

open Ordinary.RationalTest
open scoped CategoryTheory.MonObj
attribute [local instance] Component.pointTopology component_group component_hausdorff
  component_locallyCompact component_secondCountable place_secondCountable place_locallyCompact partTopology
  GlobalCentralTorus.domain_group GlobalCentralTorus.domain_hausdorff
  GlobalCentralTorus.domain_locallyCompact GlobalCentralTorus.domain_secondCountable

variable {F : Type u} [Field F] [NumberField F] {M : GlobalKGroup F}
    {W : GlobalCentralTorus M} {V : Finset (Place F)} {ζ : W.Character}
    {T : GeometricTests ζ V} {B : DistributionBasis ζ V T}
    {c : ζ.OrbitalClass V} {j : M.Indices V} {x : W.domain V j}
    {ρ : QuotientMeasure x} {a : ℂˣ}

set_option maxHeartbeats 800000 in
/-- Passing from a reference measure to a product of local measures.
The intermediate reference product needs only a single mass comparison. -/
theorem DistributionBasis.OrbitalRatio.product (ha : B.OrbitalRatio c ρ a)
    (m n : ∀ i : V, QuotientMeasure (x.val i)) {b : ℝ≥0} (hb : b ≠ 0)
    (hu : MassRatio (productMeasure T.arch x n) ρ b) :
    B.OrbitalRatio c (productMeasure T.arch x m)
      ((∏ i, scaleUnit (m i) (n i)) * Units.mk0 (b : ℂ) (by exact_mod_cast hb) * a) := by
  have hρ := productMeasure_scale T.arch x m n
  rw [MassRatio.measure _ _ hu,smul_smul] at hρ
  refine ⟨ha.represents,?_,?_⟩
  · intro f
    rw [hρ]
    exact (ha.integrable f).smul_measure_nnreal
  intro f
  have he : OrbitalLift.value (productMeasure T.arch x m) f =
      (↑((∏ i, orbitalScale (m i) (n i)) * b) : ℂ) * OrbitalLift.value ρ f := by
    rw [LocalDescendant.orbitalLift_value_eq,LocalDescendant.orbitalLift_value_eq,
      hρ,integral_smul_nnreal_measure,NNReal.smul_def,Complex.real_smul]
  rw [he,ha.value_eq,Units.val_mul,Units.val_mul,Units.coe_prod,mul_assoc]
  simp only [scaleUnit,Units.val_mk0,NNReal.coe_mul,Complex.ofReal_mul,
    NNReal.coe_prod,Complex.ofReal_prod,mul_assoc]

end Langlands.Stabilization.Geometric
