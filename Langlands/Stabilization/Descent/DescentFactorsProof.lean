import Langlands.Stabilization.Descent.DescentFactors
import Langlands.Stabilization.Descent.DescentCompactProof

/-! # Proof of the comparison of the outside factors -/

namespace Langlands.Stabilization.Descent

universe u v

namespace DescentFactor

variable {P : DescentCompact} (D : DescentFactor P)

/-- The chosen lift has the same effect on the level as the lift witnessing `Transports`. -/
private theorem level_eq (m : P.R) (hm : P.Transports m) :
    (P.level (P.j P.star)).map (D.ad m).toMonoidHom = P.level (P.y * P.j P.h) := by
  obtain ⟨fixed, e, he, eq⟩ := hm
  apply Subgroup.ext
  intro x
  obtain ⟨t, rfl⟩ := (D.ad m).surjective x
  rw [Subgroup.mem_map_equiv, (D.ad m).symm_apply_apply]
  have h : e t ∈ P.level (P.y * P.j P.h) ↔ t ∈ P.level (P.j P.star) := by
    rw [← eq, Subgroup.mem_map_equiv, e.symm_apply_apply]
  rw [← h]
  change MulAut.conj _ (P.π (e t)) ∈ P.K.map P.j ↔
    MulAut.conj _ (P.π (D.ad m t)) ∈ P.K.map P.j
  rw [D.lift m fixed, he]

private theorem comparison (m : P.R) (hm : P.Transports m) :
    D.ratio = (↑(P.ωH (P.adI * P.adM m))⁻¹ : ℂ) := by
  have ht := D.transport m hm.1
  rw [D.level_eq m hm, D.covariance m hm.1] at ht
  exact (div_eq_iff D.nonzero).mpr ht.symm

end DescentFactor

theorem descentFactors : DescentFactorsStatement.{u,v} := by
  intro W L
  let f (w : W) := (L.P w).ω (L.P w).star * ((L.P w).ω (L.P w).h)⁻¹ *
    ((L.P w).ωH (L.P w).adI)⁻¹ * ((L.P w).ω (L.P w).g)⁻¹
  have hs := L.starFinite.fun_mul L.hFinite.fun_inv
  have hsi := hs.fun_mul L.iFinite.fun_inv
  have hf : Function.HasFiniteMulSupport f := hsi.fun_mul L.gFinite.fun_inv
  constructor
  · intro w
    obtain ⟨m, hm, _⟩ := descentCompact (L.P w)
    exact ⟨m, hm, (L.D w).comparison m hm⟩
  have hr : (fun w => (L.D w).ratio) = (Units.coeHom ℂ) ∘ f := by
    funext w
    obtain ⟨m, hm, _, _, h⟩ := descentCompact (L.P w)
    rw [(L.D w).comparison m hm, h]
    rfl
  unfold DescentOutside.change
  rw [hr]
  refine ⟨hf.comp (map_one _), ?_⟩
  change (∏ᶠ w, Units.coeHom ℂ (f w)) = _
  rw [← (Units.coeHom ℂ).map_finprod hf]
  unfold f
  rw [finprod_mul_distrib hsi L.gFinite.fun_inv, finprod_mul_distrib hs L.iFinite.fun_inv,
    finprod_mul_distrib L.starFinite L.hFinite.fun_inv,
    finprod_inv_distrib, finprod_inv_distrib, finprod_inv_distrib]
  rfl

end Langlands.Stabilization.Descent
