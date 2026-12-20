import Langlands.Ngo.Counting.LisseTrace
import Langlands.Ngo.Counting.TwistedPoints

/-! # Frobenius classes and trace comparison for lisse sheaves -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

open CategoryTheory AlgebraicGeometry ProEtale Scheme.FiniteEtale LisseMonodromy

namespace Langlands.Ngo.Counting

universe u

variable {k : Type u} [Field k] [Finite k] {S : Scheme.{u}} (p : S ⟶ Spec (.of k))
  (x : S.finitePoints)

variable (t : Spec (.of (AlgebraicClosure k)) ⟶ S)

/-- Density of the union of the geometric Frobenius conjugacy classes,
allowing every path from the lifted point to the chosen base point. -/
def DenseFrobeniusClasses : Prop :=
  Dense {g : Aut (fiber t) | ∃ (y : S.finitePoints) (τ : fiber (finitePointLift p y) ≅ fiber t),
    g = Aut.of (τ.symm ≪≫ (finitePointFrobenius p y).asIso ≪≫ τ)}

variable {ℓ : ℕ} [Fact ℓ.Prime] (M : LisseMonodromy ℓ S k) (A B : LisseSheaf ℓ S)

/-- The trace on the actual stalk at the lift of the finite point. -/
def lissePointTrace : PadicAlgCl ℓ :=
  (M.rep (finitePointLift p x) A).character (finitePointFrobenius p x)

omit [Finite k] in
def stalkTransport {s t : Spec (.of (AlgebraicClosure k)) ⟶ S} (τ : fiber s ≅ fiber t) :
    StalkSpace s A ≃ₗ[PadicAlgCl ℓ] StalkSpace t A where
  toLinearMap := M.monoLinear τ A
  invFun := M.monoLinear τ.symm A
  left_inv v := by
    change M.monoLinear τ.symm A (M.monoLinear τ A v) = v
    rw [← M.monoLinear_trans, Iso.self_symm_id, M.monoLinear_refl]
  right_inv v := by
    change M.monoLinear τ A (M.monoLinear τ.symm A v) = v
    rw [← M.monoLinear_trans, Iso.symm_self_id, M.monoLinear_refl]

omit [Finite k] in
theorem character_at_transport {s : Spec (.of (AlgebraicClosure k)) ⟶ S}
    (τ : fiber s ≅ fiber t) (g : Aut (fiber s)) :
    (M.rep t A).character (Aut.of (τ.symm ≪≫ g.asIso ≪≫ τ)) = (M.rep s A).character g := by
  have h : M.rep t A (Aut.of (τ.symm ≪≫ g.asIso ≪≫ τ)) =
      (stalkTransport M A τ).conj (M.rep s A g) := by
    ext v
    change M.monoLinear (τ.symm ≪≫ g.asIso ≪≫ τ) A v = _
    rw [M.monoLinear_trans, M.monoLinear_trans]
    rfl
  rw [Representation.character, h, LinearMap.trace_conj']
  rfl

theorem character_at_point (τ : fiber (finitePointLift p x) ≅ fiber t) :
    (M.rep t A).character (Aut.of (τ.symm ≪≫ (finitePointFrobenius p x).asIso ≪≫ τ)) =
    lissePointTrace p x M A :=
  character_at_transport t M A τ (finitePointFrobenius p x)

/-- The trace criterion on a connected base, with the arithmetic density
hypothesis stated on finite étale fibers. -/
theorem common_lisseModel_iff_pointTrace [ConnectedSpace S]
    (hM : M.IsEquivalenceAt t) (hd : DenseFrobeniusClasses p t) :
    (∃ D : LisseSheaf ℓ S, LisseModel M t A D ∧ LisseModel M t B D) ↔
      ∀ y : S.finitePoints, lissePointTrace p y M A = lissePointTrace p y M B := by
  let I := Σ y : S.finitePoints, fiber (finitePointLift p y) ≅ fiber t
  let f : I → Aut (fiber t) := fun i => Aut.of (i.2.symm ≪≫ (finitePointFrobenius p i.1).asIso ≪≫ i.2)
  have hd' : Dense {g : Aut (fiber t) | ∃ i r, g = r * f i * r⁻¹} := by
    unfold DenseFrobeniusClasses at hd
    apply hd.mono
    rintro g ⟨y, τ, rfl⟩
    exact ⟨⟨y, τ⟩, 1, by simp only [inv_one, mul_one, one_mul]; rfl⟩
  rw [common_lisseModel_iff M t A B hM f hd']
  constructor
  · intro h y
    obtain ⟨τ⟩ := PreGaloisCategory.nonempty_iso_of_fiberFunctor
      (fiber (finitePointLift p y)) (fiber t)
    rw [← character_at_point p y t M A τ, ← character_at_point p y t M B τ]
    exact h ⟨y, τ⟩
  · rintro h ⟨y, τ⟩
    exact (character_at_point p y t M A τ).trans
      ((h y).trans (character_at_point p y t M B τ).symm)

end Langlands.Ngo.Counting
