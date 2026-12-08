import Langlands.Analysis.Meromorphic.RootHyperplaneRestriction
import Mathlib.Analysis.Meromorphic.Basic

/-! # Meromorphic restriction to a line transverse to the root hyperplanes -/

noncomputable section

open Set Filter
open scoped BigOperators Topology

set_option autoImplicit false

namespace Langlands.Analysis.Meromorphic

variable {n : ℕ} {ι : Type*}

/-- Restriction of the regularized function to the complex line in direction `v`. -/
def regularizedLineRestriction (f : (Fin n → ℂ) → ℂ) (D : Set (Fin n → ℂ))
    (v : Fin n → ℂ) (z : ℂ) : ℂ :=
  regularization f D (z • v)

/-- The regularized restriction to a transverse line is meromorphic in one complex
variable. Each local clearing product is nonzero on the punctured line. -/
theorem meromorphic_regularizedLineRestriction
    {L : ι → (Fin n → ℂ) →ₗ[ℂ] ℂ} {R : Set ι} {f : (Fin n → ℂ) → ℂ}
    {D : Set (Fin n → ℂ)} (hD : Dense D)
    (hp : HasRootHyperplanePoles L R f D) (v : Fin n → ℂ)
    (hv : ∀ β ∈ R, L β v ≠ 0) :
    Meromorphic (regularizedLineRestriction f D v) := by
  intro z₀
  let e := LinearEquiv.refl ℂ (Fin n → ℂ)
  obtain ⟨S, m, W, hS, hW, hvW, H, hH, heq⟩ := hp n e (z₀ • v)
  let q : (Fin n → ℂ) → ℂ := fun w => (∏ β ∈ S, L β (w - z₀ • v)) ^ m
  have hq : Differentiable ℂ q :=
    (differentiable_prod_linearForm_sub S L e (z₀ • v)).pow m
  have hdata : IsClearingData f D W q H :=
    ⟨hW, hq.differentiableOn, hH, fun w hw => (heq w hw.1 hw.2).symm⟩
  have hline : Differentiable ℂ (fun z : ℂ => z • v) := differentiable_id.smul_const v
  let Wline : Set ℂ := (fun z : ℂ => z • v) ⁻¹' W
  have hlW : Wline ∈ 𝓝 z₀ := (hW.preimage hline.continuous).mem_nhds hvW
  have hHdiff : DifferentiableOn ℂ (fun z : ℂ => H (z • v)) Wline :=
    hH.comp hline.differentiableOn (mapsTo_preimage _ _)
  have hHline : AnalyticAt ℂ (fun z : ℂ => H (z • v)) z₀ :=
    hHdiff.analyticAt hlW
  have hqline : AnalyticAt ℂ (fun z : ℂ => q (z • v)) z₀ :=
    (hq.comp hline).analyticAt z₀
  have hqne (z : ℂ) (hz : z ≠ z₀) : q (z • v) ≠ 0 := by
    refine pow_ne_zero m (Finset.prod_ne_zero_iff.mpr fun β hβ => ?_)
    rw [← sub_smul, map_smul, smul_eq_mul]
    exact mul_ne_zero (sub_ne_zero.mpr hz) (hv β (hS hβ))
  have hnear : ∀ᶠ z in 𝓝[≠] z₀, z ∈ Wline := nhdsWithin_le_nhds hlW
  refine (hHline.meromorphicAt.div hqline.meromorphicAt).congr ?_
  filter_upwards [hnear, self_mem_nhdsWithin] with z hz hne
  exact (regularization_eq_div hD hdata hz (hqne z hne)).symm

/-- A transverse line restriction agrees with the original function at each parameter
whose image lies in its domain of holomorphy. -/
theorem exists_meromorphic_smul_line_of_hasRootHyperplanePoles
    {X : Type*} [AddCommGroup X] [Module ℂ X]
    {L : ι → X →ₗ[ℂ] ℂ} {R : Set ι} {f : X → ℂ} {D : Set X}
    (hf : IsMeromorphicInCoordinatesOn f D) (hp : HasRootHyperplanePoles L R f D)
    (v : X) (hv : ∀ β ∈ R, L β v ≠ 0) :
    ∃ g : ℂ → ℂ, Meromorphic g ∧ ∀ z : ℂ, z • v ∈ D → g z = f (z • v) := by
  have : FiniteDimensional ℂ X := hf.1
  let n := Module.finrank ℂ X
  let e : (Fin n → ℂ) ≃ₗ[ℂ] X := (Module.finBasis ℂ X).equivFun.symm
  let w := e.symm v
  have htrans : ∀ β ∈ R, (L β ∘ₗ e.toLinearMap) w ≠ 0 := by
    intro β hβ
    simpa [w] using hv β hβ
  refine ⟨regularizedLineRestriction (f ∘ e) (e ⁻¹' D) w,
    meromorphic_regularizedLineRestriction (hf.2 n e).2.1 (hp.comp_linearEquiv e) w htrans, ?_⟩
  intro z hz
  have he : e (z • w) = z • v := by simp [w]
  have hmem : z • w ∈ e ⁻¹' D := by simpa only [mem_preimage, he] using hz
  rw [regularizedLineRestriction, regularization_of_mem hmem, Function.comp_apply, he]

end Langlands.Analysis.Meromorphic
