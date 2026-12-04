import Langlands.Correspondence.Laumon.CompletionSwanIndependence
import Langlands.LocalFactor.Ramification.Herbrand.SemilinearTransport

/-!
# Swan conductors under isomorphisms of valued fields

A valued-field isomorphism and a compatible isomorphism of separable closures transport the
ramification groups used in Laumon's slope summands. Thus conjugating the map through which
the ramification groups act leaves `ladicSwan` unchanged.
-/

noncomputable section

open ValuativeRel Langlands.Ramification.Local

universe uK uK' uΩ uΩ' uH uV

namespace Langlands.Henniart.Laumon

/-- The Swan conductor is unchanged by conjugating the absolute Galois action along a
semilinear isomorphism over an isomorphism of valued fields. -/
theorem ladicSwan_eq_of_semilinear
    {K : Type uK} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    {K' : Type uK'} [Field K'] [ValuativeRel K'] [TopologicalSpace K']
    [IsNonarchimedeanLocalField K']
    {Ω : Type uΩ} [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
    {Ω' : Type uΩ'} [Field Ω'] [Algebra K' Ω'] [IsSepClosure K' Ω']
    (τ₀ : K ≃+* K') (hv : ∀ a b : K, τ₀ a ≤ᵥ τ₀ b ↔ a ≤ᵥ b)
    (τ : Ω ≃+* Ω') (hτ : ∀ x : K, τ (algebraMap K Ω x) = algebraMap K' Ω' (τ₀ x))
    {H : Type uH} [Group H] (f : H →* (Ω ≃ₐ[K] Ω)) {ℓ : ℕ} [Fact ℓ.Prime]
    (A : FiniteRepresentation.{0, uH, uV} (PadicAlgCl ℓ) H) :
    ladicSwan f A = ladicSwan ((semilinearAutCongr τ₀ τ hτ).toMonoidHom.comp f) A := by
  let e := semilinearAutCongr τ₀ τ hτ
  have he (σ : Ω ≃ₐ[K] Ω) (x : Ω) : e σ (τ x) = τ (σ x) := by
    rw [semilinearAutCongr_apply, RingEquiv.symm_apply_apply]
  have comap_eq {P : Subgroup (Ω ≃ₐ[K] Ω)} {P' : Subgroup (Ω' ≃ₐ[K'] Ω')}
      (hm : P.map e.toMonoidHom = P') :
      P.comap f = P'.comap (e.toMonoidHom.comp f) := by
    rw [← Subgroup.comap_comap, ← hm, Subgroup.comap_map_eq_self_of_injective e.injective]
  apply ladicSwan_eq_of_comap_eq
  · exact comap_eq (map_localWildInertia_of_semilinear τ₀ hv τ hτ e he)
  · intro μ
    exact comap_eq
      (map_closure_iSup_localAbsoluteUpperRamificationGroup_of_semilinear τ₀ hv τ hτ e he (μ < ·))
  · intro μ
    exact comap_eq (map_localAbsoluteUpperRamificationGroup_of_semilinear τ₀ hv τ hτ e he μ)

end Langlands.Henniart.Laumon
