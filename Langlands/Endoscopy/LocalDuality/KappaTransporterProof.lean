import Langlands.Endoscopy.LocalDuality.KappaTransporter

namespace Langlands.Endoscopy.LocalDuality

open StableOrbit
open scoped _root_.CategoryTheory.MonObj

universe u v w z

/-- The inverse transporter realizes the given cocycle class and its κ-weight. -/
theorem kappaTransporter : KappaTransporterStatement.{u,v,w,z} := by
  intro hκ hdual F K _ _ _ _ _ _ _ T hT Y _ ρ L hL κ
  obtain ⟨χ, hχ, huniq⟩ := ((hκ hdual F K T hT Y ρ L hL).2 κ).1
  refine ⟨χ, ⟨hχ, ?_⟩, fun ψ hψ => huniq ψ hψ.1⟩
  intro B _ _ X _ _ _ x h e he j hj g hg
  have hσ (σ : K ≃ₐ[F] K) : σ • g⁻¹ = g⁻¹ * (e.symm (j.val σ)).val := by
    rw [smul_inv']
    exact inv_eq_of_mul_eq_one_left (hg σ)
  have hfixed : g⁻¹ • x.val ∈ MulAction.fixedPoints (K ≃ₐ[F] K) X := by
    intro σ
    have ha : (e.symm (j.val σ)).val • x.val = x.val := (e.symm (j.val σ)).property
    rw [smul_distrib_smul, x.property σ, hσ, mul_smul, ha]
  let b : Transporter B x := ⟨g⁻¹, hfixed⟩
  have hc : mapCocycle e.toMonoidHom he (transporterCocycle B x b) = j := by
    apply Subtype.ext
    funext σ
    change e ((transporterCocycle B x b).val σ) = j.val σ
    apply e.symm.injective
    rw [e.symm_apply_apply]
    apply Subtype.ext
    change (g⁻¹)⁻¹ * (σ • g⁻¹) = (e.symm (j.val σ)).val
    rw [hσ, inv_mul_cancel_left]
  have hinv : mapContinuousH1 e.toMonoidHom he (invariant B x h b) = lcClass j hj :=
    Subtype.ext (congrArg (Quotient.mk _) hc)
  refine ⟨b, rfl, hinv, ?_⟩
  rw [orbitWeight, hinv]

end Langlands.Endoscopy.LocalDuality
