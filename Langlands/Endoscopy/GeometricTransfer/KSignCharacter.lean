import Langlands.Endoscopy.GeometricTransfer.KSignBoundary
import Langlands.Endoscopy.LocalDuality.AbelianH1

/-! # Anti-invariant geometric characters on real first cohomology -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.RealPhase
open TwistedConjugacy StableOrbit LocalDuality

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ] {σ : Γ}
  {A M : Type*} [CommGroup A] [MulDistribMulAction Γ A] [CommGroup M]

/-- Evaluation of points on geometric characters, with conjugation written in
these coordinates. The geometric character group can have torsion. -/
structure Coordinates (σ : Γ) (A M : Type*) [CommGroup A] [MulDistribMulAction Γ A]
    [CommGroup M] where
  eval : A ≃* (M →* ℂˣ)
  τ : M →* M
  gal : ∀ a x, eval (σ • a) x = bar (eval a (τ x))

namespace Coordinates
variable (D : Coordinates σ A M)

def anti : Subgroup M := (MonoidHom.id M * D.τ).ker

omit [TopologicalSpace Γ] in
theorem anti_eq (x : D.anti) : D.τ x.val = x.val⁻¹ :=
  eq_inv_of_mul_eq_one_right x.property

private def evalPhase (x : D.anti) : H1 Γ A → Circle :=
  Quotient.lift (fun z => phase (D.eval (z.val σ) x.val)) (by
    rintro z t ⟨a, ha⟩
    rw [ha, map_mul, map_mul, map_inv, MonoidHom.mul_apply, MonoidHom.mul_apply,
      MonoidHom.inv_apply, D.gal, map_mul, map_mul, phase_bar, D.anti_eq, map_inv,
      map_inv, map_inv, inv_inv]
    rw [mul_comm _ (phase (D.eval (z.val σ) x.val)), mul_assoc, inv_mul_cancel, mul_one])

/-- Evaluate the phase of an anti-invariant character on the value of a cocycle
at the designated Galois element. -/
def character : D.anti →* LocallyConstantH1 Γ A →* ℂˣ :=
  MonoidHom.mk' (fun x => MonoidHom.mk' (fun y => Circle.toUnits (D.evalPhase x y.val)) (by
    rintro ⟨_, z, hz, rfl⟩ ⟨_, t, ht, rfl⟩
    change Circle.toUnits (phase (D.eval (z.val σ * t.val σ) x.val)) =
      Circle.toUnits (phase (D.eval (z.val σ) x.val)) * Circle.toUnits (phase (D.eval (t.val σ) x.val))
    rw [map_mul, MonoidHom.mul_apply, map_mul, map_mul])) (by
      intro x y
      apply MonoidHom.ext
      rintro ⟨_, z, hz, rfl⟩
      change Circle.toUnits (phase (D.eval (z.val σ) (x.val * y.val))) =
        Circle.toUnits (phase (D.eval (z.val σ) x.val)) * Circle.toUnits (phase (D.eval (z.val σ) y.val))
      rw [map_mul, map_mul, map_mul])

theorem character_class (x : D.anti) (z : Cocycle Γ A) (hz : IsLocallyConstant z.val) :
    D.character x (lcClass z hz) = Circle.toUnits (phase (D.eval (z.val σ) x.val)) := rfl

omit [TopologicalSpace Γ] in
private theorem cocycle_one (z : Cocycle Γ A) : z.val 1 = 1 := by
  have h := z.property 1 1
  rw [one_mul, one_smul] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

omit [TopologicalSpace Γ] in
theorem cocycle_bar (hs : σ * σ = 1) (z : Cocycle Γ A) (x : M) :
    bar (D.eval (z.val σ) (D.τ x)) = (D.eval (z.val σ) x)⁻¹ := by
  have he : σ • z.val σ = (z.val σ)⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← z.property, hs, cocycle_one])
  rw [← D.gal, he, map_inv, MonoidHom.inv_apply]

theorem detect (hs : σ * σ = 1) (hg : ∀ g : Γ, g = 1 ∨ g = σ)
    (y : LocallyConstantH1 Γ A) (hy : y ≠ 1) : ∃ x : D.anti, D.character x y = -1 := by
  obtain ⟨z, hz, he⟩ := y.property
  have ey : y = lcClass z hz := Subtype.ext he.symm
  rw [ey] at hy ⊢
  by_contra! h
  have hb : IsBoundary D.τ (D.eval (z.val σ)) := by
    apply (boundary_iff (D.cocycle_bar hs z)).mpr
    intro x hx
    let t : D.anti := ⟨x, show x * D.τ x = 1 by rw [hx, mul_inv_cancel]⟩
    have hu := (phase_sign (D.cocycle_bar hs z) x hx).resolve_right (h t)
    exact Circle.ext (congrArg Units.val hu)
  obtain ⟨b, hb⟩ := hb
  obtain ⟨a, rfl⟩ := D.eval.surjective b
  have ha : a = z.val σ * σ • a := by
    apply D.eval.injective
    rw [map_mul]
    exact MonoidHom.ext fun x => by rw [MonoidHom.mul_apply, D.gal]; exact hb x
  apply hy
  refine Subtype.ext (Quotient.sound ⟨a, fun g => ?_⟩)
  change 1 = a⁻¹ * z.val g * g • a
  rcases hg g with rfl | rfl
  · rw [cocycle_one, mul_one, one_smul, inv_mul_cancel]
  · rw [mul_assoc, ← ha, inv_mul_cancel]

end Coordinates
end Langlands.Endoscopy.GeometricTransfer.RealPhase
