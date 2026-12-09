import Langlands.Global.AdelesLocallyCompactProof
import Langlands.Global.AdelesSecondCountable
import Langlands.Global.PrincipalAdelesDiscreteProof
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # The finite and archimedean factors of adelic coordinate measure -/

noncomputable section

open MeasureTheory NumberField
open scoped ENNReal NNReal

namespace Langlands.Global

set_option autoImplicit false

variable (K : Type*) [Field K] [NumberField K]

local instance : MeasurableSpace (InfiniteAdeles K) := borel _
local instance : BorelSpace (InfiniteAdeles K) := ⟨rfl⟩
local instance : MeasurableSpace (FiniteAdeles K) := borel _
local instance : BorelSpace (FiniteAdeles K) := ⟨rfl⟩
local instance : MeasurableSpace (Adeles K) := borel _
local instance : BorelSpace (Adeles K) := ⟨rfl⟩

local instance : SecondCountableTopology (InfiniteAdeles K) :=
  infiniteAdeles_secondCountableTopology K
local instance : SecondCountableTopology (FiniteAdeles K) :=
  finiteAdeles_secondCountableTopology K
local instance : LocallyCompactSpace (FiniteAdeles K) := finiteAdeles_locallyCompactSpace K
local instance : T2Space (Adeles K) := adeles_t2Space K

/-- The two components of a number-field adele, with the Borel structure on the
adele ring and the product measurable structure on the components. -/
def adeleCoordinateSplit : Adeles K ≃ᵐ (InfiniteAdeles K × FiniteAdeles K) :=
  let e : Adeles K ≃ₜ (InfiniteAdeles K × FiniteAdeles K) := Homeomorph.refl _
  e.toMeasurableEquiv

variable {K}
variable (μ : Measure (Adeles K)) (μArch : Measure (InfiniteAdeles K))
  (μFin : Measure (FiniteAdeles K))

/-- An additive Haar measure on the adeles has a positive finite normalization
relative to the product of any chosen additive Haar measures on the two factors. -/
theorem exists_map_adeleCoordinateSplit_eq_smul_prod [μ.IsAddHaarMeasure]
    [μArch.IsAddHaarMeasure] [μFin.IsAddHaarMeasure] :
    ∃ c : ℝ≥0, 0 < c ∧ μ.map (adeleCoordinateSplit K) = c • μArch.prod μFin := by
  let e : Adeles K ≃+ (InfiniteAdeles K × FiniteAdeles K) := AddEquiv.refl _
  have hν : (μ.map (adeleCoordinateSplit K)).IsAddHaarMeasure :=
    AddEquiv.isAddHaarMeasure_map μ e continuous_id continuous_id
  exact ⟨_, Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _,
    Measure.isAddLeftInvariant_eq_smul _ _⟩

variable (K) (I : Type*) in
/-- Regroup a family of adeles into its archimedean and finite-adelic families. -/
def adeleCoordinatesSplit : (I → Adeles K) ≃ᵐ ((I → InfiniteAdeles K) × (I → FiniteAdeles K)) :=
  (MeasurableEquiv.piCongrRight fun _ : I => adeleCoordinateSplit K).trans
    (MeasurableEquiv.arrowProdEquivProdArrow (InfiniteAdeles K) (FiniteAdeles K) I)

@[simp] theorem adeleCoordinatesSplit_symm_apply {I : Type*}
    (x : I → InfiniteAdeles K) (y : I → FiniteAdeles K) (i : I) :
    (adeleCoordinatesSplit K I).symm (x, y) i = (x i, y i) :=
  rfl

private theorem pi_const_nnreal_smul {I X : Type*} [Fintype I] [MeasurableSpace X]
    (ν : Measure X) [SigmaFinite ν] (c : ℝ≥0) :
    (Measure.pi fun _ : I => c • ν) = c ^ Fintype.card I • (Measure.pi fun _ : I => ν) := by
  apply Measure.pi_eq
  intro s _
  simp only [Measure.coe_nnreal_smul_apply, Measure.pi_pi, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, ENNReal.coe_pow]

variable {I : Type*} [Fintype I] [SigmaFinite μArch] [SigmaFinite μFin]
  {c : ℝ≥0} (hc : μ.map (adeleCoordinateSplit K) = c • μArch.prod μFin)

include hc in
/-- Separating the two kinds of coordinates in the product of copies of an adelic
measure raises the one-coordinate normalization to the number of coordinates. -/
theorem map_adeleCoordinatesSplit_eq_smul_prod :
    (Measure.pi fun _ : I => μ).map (adeleCoordinatesSplit K I) =
      c ^ Fintype.card I • (Measure.pi fun _ : I => μArch).prod (Measure.pi fun _ : I => μFin) := by
  let e := MeasurableEquiv.piCongrRight fun _ : I => adeleCoordinateSplit K
  let s := MeasurableEquiv.arrowProdEquivProdArrow (InfiniteAdeles K) (FiniteAdeles K) I
  have he : MeasurePreserving e (Measure.pi fun _ : I => μ)
      (Measure.pi fun _ : I => c • μArch.prod μFin) :=
    measurePreserving_pi _ _ (fun _ => ⟨(adeleCoordinateSplit K).measurable, hc⟩)
  have hs := measurePreserving_arrowProdEquivProdArrow _ _ I (fun _ => μArch) (fun _ => μFin)
  change (Measure.pi fun _ : I => μ).map (s ∘ e) = _
  rw [← Measure.map_map s.measurable e.measurable, he.map_eq, pi_const_nnreal_smul,
    Measure.map_smul _ s.measurable.aemeasurable, hs.map_eq]

include hc in
/-- Fubini over the finite-adelic family and then the archimedean family of
coordinates. The hypothesis gives integrability on the original adelic space. -/
theorem integral_adeleCoordinatesSplit (hc₀ : 0 < c) (f : (I → Adeles K) → ℂ)
    (hf : Integrable f (Measure.pi fun _ : I => μ)) :
    (∫ z, f z ∂(Measure.pi fun _ : I => μ)) = (c ^ Fintype.card I : ℝ≥0) •
      ∫ y, (∫ x, f ((adeleCoordinatesSplit K I).symm (x, y))
        ∂(Measure.pi fun _ : I => μArch)) ∂(Measure.pi fun _ : I => μFin) := by
  let e := adeleCoordinatesSplit K I
  let ρ := (Measure.pi fun _ : I => μArch).prod (Measure.pi fun _ : I => μFin)
  have he : MeasurePreserving e (Measure.pi fun _ : I => μ) (c ^ Fintype.card I • ρ) :=
    ⟨e.measurable, map_adeleCoordinatesSplit_eq_smul_prod μ μArch μFin hc⟩
  have hscaled : Integrable (f ∘ e.symm) (c ^ Fintype.card I • ρ) :=
    he.symm.integrable_comp_of_integrable hf
  have hρ : Integrable (f ∘ e.symm) ρ :=
    (integrable_smul_measure
      (by exact_mod_cast (pow_pos hc₀ (Fintype.card I)).ne') ENNReal.coe_ne_top).mp hscaled
  calc
    (∫ z, f z ∂(Measure.pi fun _ : I => μ)) =
        ∫ p, (f ∘ e.symm) p ∂(c ^ Fintype.card I • ρ) := (he.symm.integral_comp' f).symm
    _ = (c ^ Fintype.card I : ℝ≥0) • (∫ p, (f ∘ e.symm) p ∂ρ) :=
      integral_smul_nnreal_measure _ _
    _ = _ := congrArg _ (integral_prod_symm _ hρ)

end Langlands.Global
