import Langlands.Endoscopy.Weighted.AuxiliaryFibre
import Langlands.Endoscopy.Weighted.RegularParameterProof

/-! # Galois action on the character lattice at a regular toral lift -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard

set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false

variable {D : BasedDatum} {F L : Type*} [Field F] [Field L] [Algebra F L]
    (ρ : Gal(L/F) →* D.datum.Aut) (S : Set D.I) (X : ToralPoint D L)

/-- A lattice action in the prescribed Levi Weyl cosets for which evaluation
at the toral vector intertwines the lattice and field actions. -/
structure ToralGaloisAction where
  action : Gal(L/F) →* (D.X ≃ₗ[ℤ] D.X)
  coset (σ) : ∃ w ∈ leviWeyl D S, action σ = w * (ρ σ).weightEquiv
  evaluate (σ) (χ) : X (action σ χ) = σ (X χ)

namespace ToralGaloisAction
variable {ρ S X} (hX : ToralRegular X) (hW : IsUnit (Nat.card D.datum.weylGroup : L))

include hX hW in
theorem unique {T : Set D.I} {r u v : D.X ≃ₗ[ℤ] D.X}
    (hu : ∃ w ∈ leviWeyl D S, u = w * r) (hv : ∃ w ∈ leviWeyl D T, v = w * r)
    (he : ∀ χ, X (u χ) = X (v χ)) : u = v := by
  obtain ⟨a, ha, rfl⟩ := hu
  obtain ⟨b, hb, rfl⟩ := hv
  have e : weylPoint a⁻¹ X = weylPoint b⁻¹ X := by
    ext χ
    obtain ⟨ψ, rfl⟩ := r.surjective χ
    exact he ψ
  rw [inv_injective (weylPoint_unique hX hW (inv_mem ha) (inv_mem hb) e)]

/-- Pointwise corrections of a stable root action are automatically coherent
at a regular vector when the ambient Weyl order is invertible. -/
def ofCorrections (hs : ∀ σ, (ρ σ).indexEquiv '' S = S)
    (hc : ∀ σ, ∃ w ∈ leviWeyl D S, ∀ χ, X ((w * (ρ σ).weightEquiv) χ) = σ (X χ))
    (hX : ToralRegular X) (hW : IsUnit (Nat.card D.datum.weylGroup : L)) :
    ToralGaloisAction ρ S X := by
  choose w hw he using hc
  let a := fun σ => w σ * (ρ σ).weightEquiv
  have ha (σ) : ∃ v ∈ leviWeyl D S, a σ = v * (ρ σ).weightEquiv := ⟨_, hw σ, rfl⟩
  have h1 : a 1 = 1 := by
    apply unique hX hW (ha 1) (T := S)
    · refine ⟨1, one_mem _, ?_⟩
      rw [map_one, one_mul]
      exact (map_one (RootPairing.Equiv.weightHom D.datum)).symm
    · exact he 1
  have hm (σ τ) : a (σ * τ) = a σ * a τ := by
    apply unique hX hW (ha (σ * τ)) (T := S)
    · refine ⟨_, mul_mem (hw σ) (conj_mem_leviWeyl _ (hs σ) (hw τ)), ?_⟩
      have e : (ρ (σ * τ)).weightEquiv = (ρ σ).weightEquiv * (ρ τ).weightEquiv :=
        map_mul ((RootPairing.Equiv.weightHom D.datum).comp ρ) σ τ
      simp only [e, a, mul_assoc, inv_mul_cancel_left]
    · intro χ
      change X ((w (σ * τ) * (ρ (σ * τ)).weightEquiv) χ) = X (a σ (a τ χ))
      exact (he (σ * τ) χ).trans ((he σ (a τ χ)).trans (congrArg σ (he τ χ))).symm
  exact ⟨⟨⟨a, h1⟩, hm⟩, ha, he⟩

variable (A : ToralGaloisAction ρ S X)

include hX hW in
theorem eq_of_evaluate {σ : Gal(L/F)} {v : D.X ≃ₗ[ℤ] D.X} {T : Set D.I}
    (hv : ∃ w ∈ leviWeyl D T, v = w * (ρ σ).weightEquiv)
    (he : ∀ χ, X (v χ) = σ (X χ)) : A.action σ = v :=
  unique hX hW (A.coset σ) hv fun χ => (A.evaluate σ χ).trans (he χ).symm

include hW in
theorem elliptic_of_twist {σ : Gal(L/F)} (hσ : ρ σ = 1) (ht : X.HasEllipticTwist S σ) :
    A.action σ⁻¹ ∈ leviWeyl D S ∧ IsLeviElliptic S (A.action σ⁻¹) := by
  obtain ⟨hr, w, hw, hel, he⟩ := ht
  have heq : A.action σ⁻¹ = w := by
    apply A.eq_of_evaluate hr hW (T := S)
    · refine ⟨w, hw, ?_⟩
      change w = w * (RootPairing.Equiv.weightHom D.datum) (ρ σ⁻¹)
      rw [map_inv, hσ, inv_one, map_one, mul_one]
    · intro χ
      apply σ.injective
      change σ (X (w χ)) = σ (σ.symm (X χ))
      rw [he, AlgEquiv.apply_symm_apply]
      exact congrArg X (w.symm_apply_apply χ)
  rw [heq]
  exact ⟨hw, hel⟩

end ToralGaloisAction
end Langlands.Endoscopy.Weighted
