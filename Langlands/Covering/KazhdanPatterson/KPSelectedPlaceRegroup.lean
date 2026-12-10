import Langlands.Covering.KazhdanPatterson.KPSelectedPlaceHaar

/-! # Regrouping the selected inversion coordinates by place -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Set
open NumberField hiding FinitePlace InfinitePlace
open Langlands.Global Langlands.LocalFactor.Archimedean
open Langlands.Global.RankinSelbergGlobal.RectangleTate
open scoped Classical

attribute [local instance] completionMeasurableSpace

private theorem measurePreserving_piUncurry {ι : Type*} {τ : ι → Type*}
    [Fintype ι] [∀ i, Fintype (τ i)] {X : ∀ i, τ i → Type*}
    [∀ i j, MeasurableSpace (X i j)] (μ : ∀ i j, Measure (X i j))
    [∀ i j, SigmaFinite (μ i j)] :
    MeasurePreserving (MeasurableEquiv.piCurry X).symm
      (Measure.pi fun i => Measure.pi (μ i))
      (Measure.pi fun p : Σ i, τ i => μ p.1 p.2) := by
  let e := MeasurableEquiv.piCurry X
  let μ₀ := Measure.pi fun i => Measure.pi (μ i)
  let (p : Σ i, τ i) : SigmaFinite (μ p.1 p.2) := inferInstanceAs (SigmaFinite (μ p.1 p.2))
  refine ⟨e.symm.measurable, (Measure.pi_eq (fun s _ => ?_)).symm⟩
  change (Measure.map e.symm μ₀) (univ.pi s) = _
  rw [e.symm.map_apply]
  have he : e.symm ⁻¹' univ.pi s = univ.pi (fun i => univ.pi fun j => s ⟨i, j⟩) := by
    ext x
    simp only [mem_preimage, mem_univ_pi]
    exact ⟨fun h i j => h ⟨i, j⟩, fun h p => h p.1 p.2⟩
  rw [he, Measure.pi_pi, Fintype.prod_sigma]
  exact Finset.prod_congr rfl fun i _ => Measure.pi_pi _ _

private theorem measurePreserving_transpose {ι τ : Type*} [Fintype ι] [Fintype τ]
    {X : τ → Type*} [∀ q, MeasurableSpace (X q)] (μ : ∀ q, Measure (X q)) [∀ q, SigmaFinite (μ q)] :
    MeasurePreserving (fun (x : ι → ∀ q, X q) q i => x i q)
      (Measure.pi fun _ : ι => Measure.pi μ)
      (Measure.pi fun q => Measure.pi fun _ : ι => μ q) := by
  let e : (Σ _ : ι, τ) ≃ (Σ _ : τ, ι) :=
    { toFun := fun p => ⟨p.2, p.1⟩
      invFun := fun p => ⟨p.2, p.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have h₁ := measurePreserving_piUncurry (fun (_ : ι) q => μ q)
  have h₂ := measurePreserving_piCongrLeft
    (α := fun p : Σ _ : τ, ι => X p.1) (fun p => μ p.1) e
  have h₃ := (measurePreserving_piUncurry (fun q (_ : ι) => μ q)).symm
  convert h₃.comp (h₂.comp h₁) using 1
  funext x q i
  let x' := (MeasurableEquiv.piCurry (fun (_ : ι) q => X q)).symm x
  change x i q = MeasurableEquiv.piCongrLeft (fun p : Σ _ : τ, ι => X p.1) e x' (e ⟨i, q⟩)
  rw [MeasurableEquiv.piCongrLeft_apply_apply]
  rfl

universe u v

variable {K : Type u} [Field K] [NumberField K] {S : Finset (FinitePlace K)}

local notation "R" => Subtype (NumberField.InfinitePlace.IsReal (K := K))
local notation "C" => Subtype (NumberField.InfinitePlace.IsComplex (K := K))

/-- Transpose the inversion and place indices in the real, complex and finite components. -/
def kpSelectedPlaceRegroup (ι : Type v) :
    (ι → mixedEmbedding.mixedSpace K × (∀ w : S, FiniteCompletion K w.1)) →
      ((R → ι → ℝ) × (C → ι → ℂ)) × (∀ w : S, ι → FiniteCompletion K w.1) :=
  fun y => ((fun w i => (y i).1.1 w, fun w i => (y i).1.2 w), fun w i => (y i).2 w)

/-- Reading the integration variables by place preserves the selected product measure. -/
def KPSelectedPlaceRegroupStatement (ι : Type v) [Fintype ι]
    (ν : ∀ w : S, Measure (FiniteCompletion K w.1)) [∀ w, SigmaFinite (ν w)] : Prop :=
  MeasurePreserving (kpSelectedPlaceRegroup (K := K) (S := S) ι)
    (Measure.pi fun _ : ι => kpSelectedPlaceMeasure ν)
    (((Measure.pi fun _ : R => Measure.pi fun _ : ι => (volume : Measure ℝ)).prod
      (Measure.pi fun _ : C => Measure.pi fun _ : ι => complexStandardMeasure.measure)).prod
      (Measure.pi fun w : S => Measure.pi fun _ : ι => ν w))

theorem measurePreserving_kpSelectedPlaceRegroup (ι : Type v) [Fintype ι]
    (ν : ∀ w : S, Measure (FiniteCompletion K w.1)) [∀ w, SigmaFinite (ν w)] :
    KPSelectedPlaceRegroupStatement ι ν := by
  let : complexStandardMeasure.measure.IsAddHaarMeasure := complexStandardMeasure.isAddHaar
  let μR : R → Measure ℝ := fun _ => volume
  let μC : C → Measure ℂ := fun _ => complexStandardMeasure.measure
  let μArch := (Measure.pi μR).prod (Measure.pi μC)
  let μFin := Measure.pi ν
  let (q : R) : SigmaFinite (μR q) := inferInstanceAs (SigmaFinite (volume : Measure ℝ))
  let (q : C) : SigmaFinite (μC q) :=
    inferInstanceAs (SigmaFinite complexStandardMeasure.measure)
  let : SigmaFinite μArch :=
    inferInstanceAs (SigmaFinite ((Measure.pi μR).prod (Measure.pi μC)))
  let : SigmaFinite μFin := inferInstanceAs (SigmaFinite (Measure.pi ν))
  have h₁ := measurePreserving_arrowProdEquivProdArrow (mixedEmbedding.mixedSpace K) _ ι
    (fun _ => μArch) (fun _ => μFin)
  have h₂ := measurePreserving_arrowProdEquivProdArrow (R → ℝ) (C → ℂ) ι
    (fun _ => Measure.pi μR) (fun _ => Measure.pi μC)
  have hR := measurePreserving_transpose (ι := ι) μR
  have hC := measurePreserving_transpose (ι := ι) μC
  have hf := measurePreserving_transpose (ι := ι) ν
  exact (((hR.prod hC).comp h₂).prod hf).comp h₁

end Langlands.KazhdanPatterson
