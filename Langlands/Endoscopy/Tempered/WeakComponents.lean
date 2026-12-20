import Langlands.Endoscopy.Tempered.WeakPacket

/-! # Component sets for the three weak intertwining comparisons -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered.WeakGlobalization

universe i s t m n

inductive Regime
  | regular
  | symplecticDouble
  | orthogonalTriple

namespace Signs

variable {I : Type i} [Fintype I] (D : Signs I)

/-- In the first case existence of a simultaneous reflection subject to
 the determinant condition is tested by membership in the component set. -/
def Pattern : Regime → Prop
  | .regular => (∃ i, D.mult i = 2) ∧ ∀ i, D.good i ∧ (D.mult i = 1 ∨ D.mult i = 2)
  | .symplecticDouble => ∃ i, ¬ D.good i ∧ D.mult i = 2 ∧
      ∀ j, j ≠ i → D.good j ∧ D.mult j = 1
  | .orthogonalTriple => ∃ i, D.good i ∧ D.mult i = 3 ∧
      ∀ j, j ≠ i → D.good j ∧ D.mult j = 1

variable {D} (G : D.Presentation.{i,s}) (M : D.residual.Presentation.{i,m})

/-- All double planes are reflected in the regular case. The exceptional
sums run over the entire component group. -/
def InSum : Regime → G.S → Prop
  | .regular => fun x => ∃ a, G.project a = x ∧ ∀ i, D.mult i = 2 → a.val i = 1
  | .symplecticDouble => fun _ => True
  | .orthogonalTriple => fun _ => True

abbrev X (c : Regime) := {x : G.S // InSum G c x}

/-- The component map from the Levi is induced by retaining exactly the
same determinant vector in the ambient group. -/
def FromLevi (j : M.S →ₗ[Bit] G.S) : Prop :=
  ∀ (b : D.residual.raw) (a : D.raw), b.val = a.val → j (M.project b) = G.project a

/-- Coordinate changes at the distinguished place are required to use the
same lifts on both sides. The last equivalence subtracts a chosen base point. -/
def Comparison (U : D.Presentation.{i,t}) (L : D.residual.Presentation.{i,n})
    (c : Regime) : Prop :=
  ∃ (f : G.S ≃ₗ[Bit] U.S) (g : M.S ≃ₗ[Bit] L.S) (j : M.S →ₗ[Bit] G.S)
    (k : L.S →ₗ[Bit] U.S) (loc : X G c ≃ X U c),
    (∀ a, f (G.project a) = U.project a) ∧
    (∀ b, g (M.project b) = L.project b) ∧
    FromLevi G M j ∧ Function.Injective j ∧ FromLevi U L k ∧ Function.Injective k ∧
    (∀ y, f (j y) = k (g y)) ∧ (∀ x, (loc x).val = f x.val) ∧
    ∀ x : X U c, ∃ x₀ : X G c, loc x₀ = x ∧
      ∃ e : X G c ≃ M.S, e x₀ = 0 ∧ ∀ y,
        j (e y) = y.val - x₀.val ∧ k (g (e y)) = (loc y).val - x.val

end Signs

/-- The global and prescribed local summation sets, with Levi coordinates
for every choice of distinguished local component. -/
def WeakComponentsStatement : Prop :=
  ∀ {I : Type i} [Fintype I] (D : Signs I) (G : D.Presentation.{i,s})
    (M : D.residual.Presentation.{i,m}) (U : D.Presentation.{i,t})
    (L : D.residual.Presentation.{i,n}) (c : Regime),
    D.Pattern c → Signs.Comparison G M U L c

end Langlands.Endoscopy.Tempered.WeakGlobalization
