import Langlands.Stabilization.Descent.DescentDoubleClasses

/-! # The two pointed cohomology arguments in MW VII.6.9 -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Endoscopy.TwistedConjugacy Endoscopy.StableOrbit Endoscopy.LocalDuality

universe u

/-- The ambient adelic covering group `A`, the adelic covering group `B`
of the centralizer with its quasi-split action and the quotient `C` by
the geometric centre. The map `j` need not be injective. -/
structure DescentPrimitive (Γ : Type u) [Group Γ] [TopologicalSpace Γ] where
  A : Type u
  B : Type u
  C : Type u
  S : Type u
  T : Type u
  [gA : Group A]
  [gB : Group B]
  [gC : Group C]
  [gS : Group S]
  [gT : Group T]
  [actA : MulDistribMulAction Γ A]
  [actB : MulDistribMulAction Γ B]
  [actC : MulDistribMulAction Γ C]
  [actS : MulDistribMulAction Γ S]
  [actT : MulDistribMulAction Γ T]
  ambient : DescentInclusion Γ S A
  quotient : DescentInclusion Γ T C
  j : B →* A
  geometric : Subgroup B
  p : B →* C
  g : A
  x : B
  β : LocallyConstant Γ B
  u : Γ → A

attribute [instance] DescentPrimitive.gA DescentPrimitive.gB DescentPrimitive.gC
  DescentPrimitive.gS DescentPrimitive.gT DescentPrimitive.actA DescentPrimitive.actB
  DescentPrimitive.actC DescentPrimitive.actS DescentPrimitive.actT

namespace DescentPrimitive

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (P : DescentPrimitive Γ)

/-- The cochain denoted by barred X on p. 866. -/
def Y (σ : Γ) : P.B := (P.β σ)⁻¹ * boundary Γ P.x σ

/-- Geometric points in the two groups and in the central quotient. -/
def Points : Prop :=
  Function.Surjective P.p ∧ (∀ (σ : Γ) b, P.p (σ • b) = σ • P.p b) ∧
  P.p.ker = Subgroup.center P.B ⊓ P.geometric ∧
  (∀ b, P.p b ∈ P.quotient.j.range ↔ b ∈ P.geometric) ∧
  (∀ b ∈ P.geometric, P.j b ∈ P.ambient.j.range) ∧
  (∀ b, (∀ c, Commute (P.j b) (P.j c)) → b ∈ Subgroup.center P.B) ∧
  P.x ∈ P.geometric ∧ ∀ (σ : Γ) b, b ∈ P.geometric → σ • b ∈ P.geometric

/-- Comparison (12), the formula for `X(σ)u(σ)` and the rationality of the
lifted torus differential in the action twisted by the Weyl lift. -/
def Comparison : Prop :=
  (∀ (σ : Γ) b, let w := (P.j (boundary Γ P.x σ))⁻¹ * P.u σ
               P.j (σ • b) = w * (σ • P.j b) * w⁻¹) ∧
  (∀ σ, P.u σ = P.j (P.β σ) * boundary Γ P.g σ ∧ P.u σ ∈ P.ambient.j.range) ∧
  ∀ σ τ, let c := boundary Γ P.x σ
         (P.β (σ * τ))⁻¹ * (c * (σ • P.β τ) * c⁻¹) * P.β σ ∈ P.geometric

/-- Surjectivity for the central quotient and the neutral kernel for the
ambient simply connected group. -/
def Principles : Prop :=
  Function.Surjective (mapContinuousH1 P.quotient.j P.quotient.equivariant) ∧
  ∀ c ∈ P.ambient.kernelSet, c.val = neutral Γ P.S

end DescentPrimitive

/-- Rationality and centrality of the defect, the quotient cocycle, the
comparison (13) and factorization by a geometric element and a fixed point. -/
def DescentPrimitiveStatement : Prop :=
  ∀ {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (P : DescentPrimitive Γ),
    P.Points → P.Comparison →
    (∀ σ τ, P.Y σ * σ • P.Y τ * (P.Y (σ * τ))⁻¹ ∈ Subgroup.center P.B ⊓ P.geometric) ∧
    (∃ c : Cocycle Γ P.C, IsLocallyConstant c.val ∧ ∀ σ, c.val σ = P.p (P.Y σ)) ∧
    (P.Principles → ∃ (a : P.B) (r : P.S) (h : fixedGroup Γ P.A),
      P.g = P.j a * P.ambient.j r * h.val ∧
      ∀ σ : Γ, a⁻¹ * P.Y σ * σ • a ∈ P.geometric ∧
        (∃ b ∈ P.geometric, boundary Γ ((P.j a)⁻¹ * P.g) σ = P.j b * P.u σ) ∧
        ∃ b ∈ P.geometric, P.u σ * (σ • P.ambient.j r) * (P.ambient.j r)⁻¹ = P.j b)

end Langlands.Stabilization.Descent
