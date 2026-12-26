import Langlands.Stabilization.Spectral.SharpPoints
import Langlands.Shimura.Unitary.KottwitzDualGroup

/-! # Square roots in the sharp group of twisted GL(n) -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3600
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Matrix Classical

namespace Langlands.Stabilization.Spectral.Examples

open GroupScheme TwistedElliptic Sharp Shimura.KottwitzDual

variable {k : Type} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  {θ : G ≅ G} {n : ℕ}

/-- Matrix coordinates on geometric points, with the Galois action and
the pinned inverse transpose written in those coordinates. -/
structure GLChart (θ : G ≅ G) (n : ℕ) where
  matrix : Geom G ≃* GL (Fin n) (AlgebraicClosure k)
  galois : ∀ (σ : Gal k) x i j, (matrix (σ • x)).val i j = σ ((matrix x).val i j)
  pinned : ∀ x, matrix (G.affinePointsTarget θ.hom _ x) =
    twist n (AlgebraicClosure k) (matrix x)

namespace GLChart

variable (C : GLChart θ n)

def scalar : (AlgebraicClosure k)ˣ →* Geom G :=
  C.matrix.symm.toMonoidHom.comp (Matrix.GeneralLinearGroup.scalar (Fin n))

def IsScalar (z : kˣ) (b : rationalPoints G) : Prop :=
  geometricPoint b = C.scalar (Units.map (algebraMap k (AlgebraicClosure k)).toMonoidHom z)

/-- The sharp point of a geometric scalar square root of `z`. -/
def Root (z : kˣ) (a : Points θ) : Prop :=
  ∃ r : (AlgebraicClosure k)ˣ, (r : AlgebraicClosure k) ^ 2 = algebraMap k _ (z : k) ∧
    quotient θ (C.scalar r) = a.val

/-- MW's local correspondence `ξ ≃ μ`. -/
def Corresponds (ξ : Points θ →* ℂˣ) (central : kˣ →* ℂˣ) : Prop :=
  ∀ z a, C.Root z a → ξ a = central z

end GLChart

/-- The local construction in MW X.8.3, including generation, the
conjugation formula and uniqueness of the corresponding character. -/
def GLSharpStatement : Prop :=
  ∀ {k : Type} [Field k] [CharZero k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
    {θ : G ≅ G} {n : ℕ}, 0 < n → ∀ C : GLChart θ n,
    (∀ x, x ∈ fixedCenter θ ↔ x = 1 ∨ x = C.scalar (-1)) ∧
    (∀ z, ∃ b, C.IsScalar z b) ∧
    (∀ z, ∃! a, C.Root z a) ∧
    (∀ x : Points θ, ∃ (z : kˣ) (a : Points θ) (p : rationalPoints G),
      C.Root z a ∧ x = a * rational θ p) ∧
    (∀ z b a, C.IsScalar z b → C.Root z a → ∀ p, Conjugates θ a p (b⁻¹ * p)) ∧
    (∀ (ξ χ : Points θ →* ℂˣ) (central : kˣ →* ℂˣ),
      ξ.comp (rational θ) = 1 → χ.comp (rational θ) = 1 →
      C.Corresponds ξ central → C.Corresponds χ central → ξ = χ) ∧
    ∀ central : kˣ →* ℂˣ, (∀ z, central z ^ 2 = 1) →
      ∃ ξ : Points θ →* ℂˣ, ξ.comp (rational θ) = 1 ∧ C.Corresponds ξ central

end Langlands.Stabilization.Spectral.Examples

#check Langlands.Stabilization.Spectral.Examples.GLChart
#check Langlands.Stabilization.Spectral.Examples.GLSharpStatement
