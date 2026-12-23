import Langlands.Stabilization.TwistedElliptic.TotalZero
import Langlands.Endoscopy.TwistedConjugacy

/-! # The local central pair in the construction of the descent homomorphism -/

namespace Langlands.Stabilization.Descent

open TwistedElliptic Endoscopy.TwistedConjugacy

universe u

/-- Geometric point maps of a central covering, with the complex of centres. -/
structure DescentCover {Γ : Type u} [Group Γ] [TopologicalSpace Γ] (D : CoeffComplex Γ)
    (S G : Type u) [Group S] [Group G] [MulDistribMulAction Γ S] [MulDistribMulAction Γ G] where
  π : S →* G
  b : D.B →* S
  c : D.C →* G
  equivariant : ∀ (σ : Γ) (x : S), π (σ • x) = σ • π x
  actB : ∀ σ x, b (D.β σ x) = σ • b x
  actC : ∀ σ x, c (D.γ σ x) = σ • c x
  injB : Function.Injective b
  injC : Function.Injective c
  centralB : b.range ≤ Subgroup.center S
  centralC : c.range ≤ Subgroup.center G
  square : ∀ x, π (b x) = c (D.g x)
  preimage : ∀ x, π x ∈ c.range → x ∈ b.range
  factors : ∀ g : G, ∃ (z : D.C) (x : S), c z * π x = g
  discrete : ∀ x : S, IsLocallyConstant (fun σ : Γ => σ • x)

namespace DescentCover

variable {Γ S G : Type u} [Group Γ] [TopologicalSpace Γ] [Group S] [Group G]
  [MulDistribMulAction Γ S] [MulDistribMulAction Γ G] {D : CoeffComplex Γ}
  (P : DescentCover D S G)

/-- The formula $(\chi_v,z z_v^{-1})$ of VII.7.6 before taking its class. -/
def IsPair (z w : D.C) (y x : S) (t : D.cycles) : Prop :=
  t.val.1 = 1 ∧ t.val.2.2 = z / w ∧
    ∀ σ : Γ, P.b (t.val.2.1 σ) = σ • x * x⁻¹ * y * (σ • y)⁻¹

end DescentCover

/-- The pair for a fixed quotient exists, is independent in cohomology
of the two factorizations, and computes a homomorphism on fixed points. -/
def DescentCentralPairStatement : Prop :=
  ∀ (Γ : Type u) [Group Γ] [TopologicalSpace Γ] (D : CoeffComplex Γ) [Subsingleton D.A]
    (S G : Type u) [Group S] [Group G] [MulDistribMulAction Γ S] [MulDistribMulAction Γ G]
    (P : DescentCover D S G),
    ∃! ab : fixedGroup Γ G →* D.H0,
      ∀ (g : fixedGroup Γ G) (z w : D.C) (y x : S),
        P.c z * P.π y = P.c w * P.π x * g.val →
        (∃ t : D.cycles, P.IsPair z w y x t) ∧
          ∀ t : D.cycles, P.IsPair z w y x t → D.classOf t = ab g

end Langlands.Stabilization.Descent
