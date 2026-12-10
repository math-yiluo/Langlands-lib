import Langlands.Representation.RealReductive.UnitaryLieBoostCutoffIntegral

/-!
# Factorwise product measures in boost coordinates

The product boost preserves the separation into the signature factors. Pushing
forward each boost measure first gives the same measure on the product group.
-/

open Langlands.LinearLieGroup Langlands.Shimura Matrix MeasureTheory MeasureTheory.Measure
open scoped Matrix.Norms.L2Operator

namespace Langlands.RealReductive

noncomputable section

set_option autoImplicit false

variable {ι : Type*} [Fintype ι] {n : ℕ} (p : ι → ℕ)

local notation "G" => productUnitaryGroup ι n p
local notation "U" i:max => signatureUnitary n (p i)
local notation "Pos" i:max => Fin (min n (p i))
local notation "Neg" i:max => Fin (n - min n (p i))
local notation "Cross" i:max => Matrix (Pos i) (Neg i) ℂ
local notation "Compact" i:max => unitaryGroup (Pos i) ℂ × unitaryGroup (Neg i) ℂ

private local instance (m k : ℕ) :
    SecondCountableTopology (Matrix (Fin m) (Fin k) ℂ) :=
  inferInstanceAs (SecondCountableTopology (Fin m → Fin k → ℂ))

private local instance (m k : ℕ) :
    LocallyCompactSpace (Matrix (Fin m) (Fin k) ℂ) :=
  inferInstanceAs (LocallyCompactSpace (Fin m → Fin k → ℂ))

private local instance (m : ℕ) :
    SecondCountableTopology (unitaryGroup (Fin m) ℂ) :=
  TopologicalSpace.Subtype.secondCountableTopology _

private local instance (r : ℕ) :
    SecondCountableTopology (signatureUnitary n r) :=
  secondCountableTopology_subgroup _

variable
  [mU : ∀ i : ι, MeasurableSpace (signatureUnitary n (p i))]
  [bU : ∀ i : ι, BorelSpace (signatureUnitary n (p i))]

/-- Transport a product of measures on the signature factors to the group
on the product matrix algebra. -/
def unitaryLieFactorProductMeasure (μ : ∀ i, Measure (U i)) : Measure G :=
  Measure.map (unitaryProductFactorEquiv p).symm (Measure.pi μ)

theorem isHaarMeasure_unitaryLieFactorProductMeasure (μ : ∀ i, Measure (U i))
    [∀ i, IsHaarMeasure (μ i)] :
    IsHaarMeasure (unitaryLieFactorProductMeasure p μ) := by
  let (i : ι) : LocallyCompactSpace (U i) :=
    (isExpLieAlgebra_signatureUnitary n (p i)).locallyCompactSpace
  let (i : ι) : SigmaFinite (μ i) := inferInstance
  let : IsHaarMeasure (Measure.pi μ) := Measure.pi.isHaarMeasure μ
  exact (unitaryProductFactorEquiv p).symm.isHaarMeasure_map (Measure.pi μ)

variable
  [mCompact : ∀ i : ι, MeasurableSpace
    (unitaryGroup (Fin (min n (p i))) ℂ × unitaryGroup (Fin (n - min n (p i))) ℂ)]
  [bCompact : ∀ i : ι, BorelSpace
    (unitaryGroup (Fin (min n (p i))) ℂ × unitaryGroup (Fin (n - min n (p i))) ℂ)]

/-- The flat and compact boost measures can be pushed forward in each
signature factor before forming their product. -/
theorem unitaryLieBoostHaar_eq_factorProductMeasure (η : ∀ i, Measure (Compact i))
    [∀ i, SigmaFinite (η i)] :
    unitaryLieBoostHaar p η = unitaryLieFactorProductMeasure p
      (fun i => signatureBoostStandardHaarMeasure signatureBoostCrossMeasure (η i)) := by
  let e (i : ι) : Cross i × Compact i ≃ₜ U i :=
    signatureBoostStandardTrivialization
  let ν (i : ι) : Measure (Cross i × Compact i) :=
    signatureBoostCrossMeasure.prod (η i)
  let f (x : ∀ i, Cross i × Compact i) (i : ι) := e i (x i)
  let (i : ι) : SecondCountableTopology (Cross i × Compact i) := inferInstance
  let (i : ι) : OpensMeasurableSpace (Cross i × Compact i) := inferInstance
  have he (i : ι) : Measurable (e i) := (e i).continuous.measurable
  have hf : Measurable f :=
    measurable_pi_iff.2 fun i => (he i).comp (measurable_pi_apply i)
  let (i : ι) : SigmaFinite (ν i) :=
    inferInstanceAs (SigmaFinite (signatureBoostCrossMeasure.prod (η i)))
  let (i : ι) : SigmaFinite ((ν i).map (e i)) :=
    (e i).toMeasurableEquiv.sigmaFinite_map
  have hg : Measurable ((unitaryProductFactorEquiv p).symm : (∀ i, U i) → G) :=
    (unitaryProductFactorEquiv p).symm.continuous.measurable
  change Measure.map ((unitaryProductFactorEquiv p).symm ∘ f) (Measure.pi ν) =
    Measure.map (unitaryProductFactorEquiv p).symm (Measure.pi fun i => (ν i).map (e i))
  rw [← Measure.map_map hg hf, Measure.pi_map_pi (fun i => (he i).aemeasurable)]

omit mU bU in
theorem isHaarMeasure_unitaryLieBoostHaar (η : ∀ i, Measure (Compact i))
    [∀ i, IsHaarMeasure (η i)] :
    IsHaarMeasure (unitaryLieBoostHaar p η) := by
  let (i : ι) : MeasurableSpace (U i) := borel _
  let (i : ι) : BorelSpace (U i) := ⟨rfl⟩
  let (k : ℕ) : CompactSpace (unitaryGroup (Fin k) ℂ) :=
    isCompact_iff_compactSpace.mp Langlands.Group.StarPolarCyclic.isCompact_unitaryGroup
  let (i : ι) : SigmaFinite (η i) := inferInstance
  let (i : ι) :
      IsHaarMeasure (signatureBoostStandardHaarMeasure signatureBoostCrossMeasure (η i)) :=
    isHaarMeasure_signatureBoostStandardHaarMeasure _ _
  rw [unitaryLieBoostHaar_eq_factorProductMeasure p η]
  exact isHaarMeasure_unitaryLieFactorProductMeasure p _

end

end Langlands.RealReductive
