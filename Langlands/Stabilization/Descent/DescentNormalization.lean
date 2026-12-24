import Langlands.Stabilization.TwistedElliptic.TotalZero

/-! # Normalizing a cochain in the kernel of the descent projection -/

namespace Langlands.Stabilization.Descent

open TwistedElliptic

universe u

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ]

/-- Projection from adelic coefficients to relative coefficients with the
subgroups used to normalize the two components of the lifted cochain. -/
structure DescentRelative (D E : CoeffComplex Γ) where
  p : D.Map E
  onto : Function.Surjective p.b
  A : Type u
  [groupA : CommGroup A]
  [act : MulDistribMulAction Γ A]
  globalA : Subgroup A
  stableA : ∀ (σ : Γ) a, a ∈ globalA → σ • a ∈ globalA
  j : A →* D.B
  equiv : ∀ (σ : Γ) a, j (σ • a) = D.β σ (j a)
  fixed : ∀ a, D.g (j a) = 1
  globalMap : globalA.map j ≤ p.b.ker
  Z : Subgroup D.B
  stableZ : ∀ σ b, b ∈ Z → D.β σ b ∈ Z
  C : Subgroup D.C
  stableC : ∀ σ c, c ∈ C → D.γ σ c ∈ C
  splitC : p.c.ker ≤ C ⊔ p.b.ker.map D.g
  splitB : p.b.ker ⊓ C.comap D.g ≤ Z ⊔ globalA.map j

attribute [instance] DescentRelative.groupA DescentRelative.act

namespace DescentRelative

variable {D E : CoeffComplex Γ} (R : DescentRelative D E)

/-- The two-cochain of a lift of the first component. -/
def defect (b : LocallyConstant Γ R.A) (σ τ : Γ) : R.A :=
  σ • b τ * b σ / b (σ * τ)

/-- The cochain of VII.7.7(4), in multiplicative conventions. -/
def delta (x : D.B) (b : LocallyConstant Γ R.A) (k g : D.cycles) (σ : Γ) : D.B :=
  x / D.β σ x * R.j (b σ) * k.val.2.1 σ * g.val.2.1 σ

/-- Relative representative of the product of the three terms. -/
def Product (b : LocallyConstant Γ R.A) (k g : D.cycles) (t : E.cycles) : Prop :=
  (∀ σ, t.val.2.1 σ = R.p.b (R.j (b σ) * k.val.2.1 σ * g.val.2.1 σ)) ∧
    t.val.2.2 = R.p.c (k.val.2.2 * g.val.2.2)

end DescentRelative

/-- Reduction to a central defect and a central cochain in VII.7.7(4)–(7). -/
def DescentNormalizationStatement : Prop :=
  ∀ (Γ : Type u) [Group Γ] [TopologicalSpace Γ]
    (D E : CoeffComplex Γ) [Subsingleton D.A] [Subsingleton E.A]
    (R : DescentRelative D E) (b : LocallyConstant Γ R.A) (k g : D.cycles) (t : E.cycles),
    D.DiscreteAction → (∀ σ τ, R.defect b σ τ ∈ R.globalA) →
    R.Product b k g t → E.classOf t = 1 →
    ∃ (x : D.B) (z : D.C) (b' : LocallyConstant Γ R.A),
      z ∈ R.C ∧ k.val.2.2 * g.val.2.2 / D.g x = z ∧
      (∀ σ, b σ / b' σ ∈ R.globalA) ∧ R.Product b' k g t ∧
      (∀ σ, R.delta x b' k g σ ∈ R.Z ⊓ R.p.b.ker ∧
        D.g (R.delta x b' k g σ) = D.γ σ z / z) ∧
      ∀ σ τ, R.defect b' σ τ ∈ R.globalA ⊓ R.Z.comap R.j

end Langlands.Stabilization.Descent
