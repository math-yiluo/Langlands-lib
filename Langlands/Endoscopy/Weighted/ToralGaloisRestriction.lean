import Langlands.Endoscopy.Weighted.ToralGaloisAction
import Langlands.Endoscopy.Weighted.ToralCentralizers

/-! # Field restriction and chart comparison for toral actions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ToralGaloisAction
open _root_.AlgebraicGeometry GroupScheme Nonstandard Langlands.Ngo.Nonstandard

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

variable {D : BasedDatum} {F L : Type*} [Field F] [Field L] [Algebra F L]
    {ρ : Gal(L/F) →* D.datum.Aut} {S : Set D.I} {X : ToralPoint D L}
    (A : ToralGaloisAction ρ S X)

/-- Restrict the representation along a decomposition homomorphism and
transport the vector through the compatible field embedding. -/
def restrict {Q K : Type*} [Field Q] [Field K] [Algebra Q K]
    (i : L →+* K) (p : Gal(K/Q) →* Gal(L/F)) (η : Gal(K/Q) →* D.datum.Aut)
    (hp : ∀ τ x, i (p τ x) = τ (i x)) (hη : ∀ τ, ρ (p τ) = η τ) :
    ToralGaloisAction η S (i.toAddMonoidHom.toIntLinearMap.comp X) where
  action := A.action.comp p
  coset τ := by
    rw [← hη]
    exact A.coset (p τ)
  evaluate τ χ := (congrArg i (A.evaluate (p τ) χ)).trans (hp τ (X χ))

/-- Enlarge the Weyl group and change the prescribed action by a twist in
the larger group, preserving the action on the lattice. -/
def enlarge {M : Set D.I} {σ : Gal(L/F) →* D.datum.Aut} (h : S ⊆ M)
    (ht : ∀ τ, (ρ τ).weightEquiv * (σ τ).weightEquiv⁻¹ ∈ leviWeyl D M) :
    ToralGaloisAction σ M X where
  action := A.action
  coset τ := by
    obtain ⟨w, hw, he⟩ := A.coset τ
    exact ⟨_, mul_mem (leviWeyl_mono h hw) (ht τ), by rw [he, mul_assoc, inv_mul_cancel_right]⟩
  evaluate := A.evaluate

variable {Γ : Type*} [Group Γ] {η : Γ →* D.datum.Aut}
    {π : Gal(SeparableClosure F/F) →* Γ} {Y : ToralPoint D (SeparableClosure F)}
    {T : CommGroupScheme (Spec (CommRingCat.of F))} {e : D.X ≃ₗ[ℤ] geometricCharacters T}

/-- A toral chart at the same regular vector realizes the lattice action. -/
theorem latticeAction_eq (B : ToralGaloisAction (η.comp π) S Y) (hY : ToralRegular Y)
    (hW : IsUnit (Nat.card D.datum.weylGroup : SeparableClosure F))
    (he : ToralChart S η π Y e) (τ : Gal(SeparableClosure F/F)) :
    latticeAction e τ = (B.action τ).toLinearMap := by
  obtain ⟨⟨w, hw, hw'⟩, heval⟩ := he τ
  rw [hw'] at heval ⊢
  have h : B.action τ = w * (η (π τ)).weightEquiv :=
    B.eq_of_evaluate hY hW (T := S) ⟨w, hw, rfl⟩ heval
  rw [h]

end Langlands.Endoscopy.Weighted.ToralGaloisAction
