import Langlands.Stabilization.TwistedElliptic.TotalZero

/-! # The cohomology sequence and the two local lifts in the parameter count -/

namespace Langlands.Stabilization.Descent

open TwistedElliptic

universe u

namespace Tamagawa

variable {Γ : Type u} [Group Γ] (D : CoeffComplex Γ)

/-- The first term, shifted into degree `-1`. -/
def first : CoeffComplex Γ where
  A := PUnit
  B := D.A
  C := PUnit
  α := 1
  β := D.α
  γ := 1
  f := 1
  g := 1
  naturalF := by intros; simp
  naturalG := by intros; exact Subsingleton.elim _ _
  complex := by intros; rfl

/-- The subcomplex in degrees `-1,0`. -/
def lastTwo : CoeffComplex Γ where
  A := PUnit
  B := D.B
  C := D.C
  α := 1
  β := D.β
  γ := D.γ
  f := 1
  g := D.g
  naturalF := by intros; simp
  naturalG := D.naturalG
  complex := by intros; exact map_one _

instance : Subsingleton (first D).A := inferInstanceAs (Subsingleton PUnit)
instance : Subsingleton (first D).C := inferInstanceAs (Subsingleton PUnit)
instance : Subsingleton (lastTwo D).A := inferInstanceAs (Subsingleton PUnit)

/-- The first differential induces the map `q₁` on classes. -/
def qOne : (first D).Map (lastTwo D) where
  a := 1
  b := D.f
  c := 1
  actA := by intros; exact Subsingleton.elim _ _
  actB := D.naturalF
  actC := by intros; simp
  squareF := by intros; exact map_one _
  squareG := fun x => (D.complex x).symm

/-- Inclusion into the full three-term complex. -/
def inclusion : (lastTwo D).Map D where
  a := 1
  b := MonoidHom.id _
  c := MonoidHom.id _
  actA := by intros; simp
  actB := by intros; rfl
  actC := by intros; rfl
  squareF := by intros; exact (map_one _).symm
  squareG := by intros; rfl

/-- Vanishing of continuous second cohomology of the first term. -/
def VanishesTwo [TopologicalSpace Γ] : Prop :=
  ∀ a : Γ × Γ → D.A, IsLocallyConstant a →
    (∀ σ τ υ, D.α σ (a (τ,υ)) * a (σ,τ * υ) = a (σ * τ,υ) * a (σ,τ)) →
    ∃ u : LocallyConstant Γ D.A, ∀ σ τ, D.α σ (u τ) * u σ / u (σ * τ) = a (σ,τ)

/-- Vanishing of continuous first cohomology of the kernel in degree zero. -/
def VanishesKernelOne [TopologicalSpace Γ] (R : CoeffComplex Γ)
    (φ : R.Map (lastTwo D)) : Prop :=
  ∀ a : Γ → R.C, IsLocallyConstant a → (∀ σ, φ.c (a σ) = 1) →
    (∀ σ τ, R.γ σ (a τ) * a σ = a (σ * τ)) →
    ∃ t : R.C, φ.c t = 1 ∧ ∀ σ, R.γ σ t / t = a σ

end Tamagawa

open Tamagawa

/-- Exactness at the two-term complex, surjectivity onto the full complex
and the additional local lift through a kernel with vanishing H¹. -/
def TamagawaCohomologyStatement : Prop :=
  ∀ (Γ : Type u) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
    (D : CoeffComplex Γ), D.DiscreteAction → VanishesTwo D →
    (qOne D).onH0.range = (inclusion D).onH0.ker ∧
    Function.Surjective (inclusion D).onH0 ∧
    ∀ (R : CoeffComplex Γ) [Subsingleton R.A] (φ : R.Map (lastTwo D)),
      R.DiscreteAction → Function.Bijective φ.b → Function.Surjective φ.c →
      VanishesKernelOne D R φ →
      Function.Surjective φ.onH0 ∧ Function.Surjective ((inclusion D).onH0.comp φ.onH0)

end Langlands.Stabilization.Descent
