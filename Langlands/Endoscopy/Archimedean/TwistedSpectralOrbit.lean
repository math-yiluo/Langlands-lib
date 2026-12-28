import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.Analysis.Complex.Basic
import Mathlib.GroupTheory.GroupAction.Defs

/-! # Weyl orbits on the shifted fixed space -/

noncomputable section
namespace Langlands.Endoscopy.Archimedean

universe u v w

namespace SpectralChamber

variable {ι : Type u} {M : Type v} {N : Type w} [AddCommGroup M] [Module ℝ M]
  [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N) (θ : P.Aut)

/-- The Weyl subgroup fixed by conjugation by the twist. -/
def fixedWeyl : Subgroup P.weylGroup where
  carrier := {w | Commute θ w.val}
  one_mem' := Commute.one_right _
  mul_mem' := fun ha hb => Commute.mul_right ha hb
  inv_mem' := fun ha => Commute.inv_right ha

/-- Coordinates on the affine parameter space relative to the central shift. -/
@[ext] structure FixedForm where
  val : M →ₗ[ℝ] ℂ
  fixed : ∀ m, val (θ • m) = val m

instance : MulAction (fixedWeyl P θ) (FixedForm P θ) where
  smul w x :=
    { val := x.val.comp (w.val.val⁻¹).weightEquiv.toLinearMap
      fixed := by
        intro m
        have hw : Commute θ w.val.val := w.property
        change x.val (w.val.val⁻¹ • θ • m) = x.val (w.val.val⁻¹ • m)
        rw [← mul_smul, ← hw.inv_right.eq, mul_smul, x.fixed] }
  one_smul x := by
    apply FixedForm.ext
    ext m : 1
    change x.val ((1 : P.Aut)⁻¹ • m) = x.val m
    rw [inv_one, one_smul]
  mul_smul w t x := by
    apply FixedForm.ext
    ext m : 1
    change x.val ((w.val.val * t.val.val)⁻¹ • m) = x.val (t.val.val⁻¹ • w.val.val⁻¹ • m)
    rw [mul_inv_rev, mul_smul]

/-- A spectral type in coordinates centered at the chosen shift. -/
abbrev SpectralType := MulAction.orbitRel.Quotient (fixedWeyl P θ) (FixedForm P θ)

def typeOf (x : FixedForm P θ) : SpectralType P θ := Quotient.mk _ x

/-- Membership of the second parameter in the ordinary Weyl orbit of the first. -/
def InOrbit (x y : M →ₗ[ℝ] ℂ) : Prop := ∃ w : P.weylGroup, ∀ m, y m = x (w • m)

end SpectralChamber

open SpectralChamber

/-- Ordinary orbits satisfying the twisted infinitesimal character equation
meet the shifted fixed space in exactly one spectral type. -/
def TwistedSpectralOrbitStatement : Prop :=
  ∀ {ι : Type u} {M : Type v} {N : Type w} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N) [Finite ι]
    [P.IsCrystallographic] (f : Module.Dual ℝ M), (∀ i, f (P.root i) ≠ 0) →
    ∀ θ : P.Aut, (∀ i, 0 < f (P.root i) ↔ 0 < f (θ • P.root i)) →
    ∀ δ ω : M →ₗ[ℝ] ℂ, (∀ w : P.weylGroup, ∀ m, δ (w • m) = δ m) →
    (∀ m, δ (θ • m) = δ m + ω m) →
    (∀ y z : FixedForm P θ, typeOf P θ y = typeOf P θ z ↔ InOrbit P (δ + y.val) (δ + z.val)) ∧
    ∀ x : M →ₗ[ℝ] ℂ, (∃ w : P.weylGroup, ∀ m, x (θ • m) = x (w • m) + ω m) ↔
      ∃! T : SpectralType P θ, ∀ y : FixedForm P θ, typeOf P θ y = T ↔ InOrbit P x (δ + y.val)

end Langlands.Endoscopy.Archimedean
