import Langlands.Stabilization.Descent.DescentWeylComparison

/-! # Passing from the Weyl comparison to the nonabelian cochain -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Endoscopy.TwistedConjugacy TwistedElliptic DescentGauge

universe u

/-- MW VII.6.9, the geometric torus correction and the action identity (12). -/
theorem descentWeylComparison : DescentWeylComparisonStatement.{u} := by
  intro Γ _ _ D R P W V β A hw hp hA
  obtain ⟨hl, hd, hb, hu, hc⟩ := hw
  obtain ⟨_, _, _, _, geometric, _⟩ := hp
  let b := fun s => W.adjuster s * W.lift s
  have hdiff (σ τ : Γ) : differential b σ τ ∈ W.geometric ∧
      differential β σ τ ∈ R.proj.ker := by
    constructor
    · have hadj : differential W.adjuster σ τ ∈ W.geometric :=
        W.geometric.div_mem (W.geometric.mul_mem (W.correction σ)
          (W.stable σ _ (W.correction τ))) (W.correction _)
      rw [show differential b σ τ = differential W.adjuster σ τ * differential W.lift σ τ by
        simp only [differential, b, smul_mul', div_eq_mul_inv, mul_inv_rev]
        ac_rfl]
      exact W.geometric.mul_mem hadj (hd σ τ)
    · have h := W.geoPush _ (hd σ τ)
      rw [differential, map_div, map_mul, W.equiv, (hl σ).1, (hl τ).1, (hl _).1] at h
      exact h
  have product (σ : Γ) : P.u σ = P.j (W.tor (W.adjuster σ)) * W.inc (A σ) * W.base σ := by
    rw [hu, (hl σ).2, map_mul, map_mul, W.square (W.lift σ), (hl σ).1,
      (hb σ).1, (hA σ).1, map_div]
    simp only [div_eq_mul_inv]
    group
  refine ⟨product, hdiff, ?_, fun σ => ⟨hu σ,?_⟩, ?_⟩
  · intro σ y
    dsimp only
    have H := hc σ y
    dsimp only at H
    calc
      _ = (P.j (boundary Γ P.x σ))⁻¹ *
          (P.j (boundary Γ P.x σ) * P.j (σ • y) * (P.j (boundary Γ P.x σ))⁻¹) *
          P.j (boundary Γ P.x σ) := by group
      _ = _ := by rw [← H]; group
  · rw [product]
    exact P.ambient.j.range.mul_mem (P.ambient.j.range.mul_mem
      (geometric _ (W.geo _ (W.correction σ))) (W.geoAmbient _ (hA σ).2)) (hb σ).2
  · intro σ τ
    dsimp only
    rw [(hl _).2, (hl _).2, (hl _).2, W.action, ← map_inv, ← map_mul, ← map_mul]
    apply W.geo
    change (b (σ * τ))⁻¹ * (σ • b τ) * b σ ∈ W.geometric
    rw [show (b (σ * τ))⁻¹ * (σ • b τ) * b σ = differential b σ τ by
      rw [differential, div_eq_mul_inv]
      ac_rfl]
    exact (hdiff σ τ).1

end Langlands.Stabilization.Descent
