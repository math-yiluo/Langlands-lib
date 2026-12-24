import Langlands.Endoscopy.Tempered.TransverseSectionStatement
import Mathlib.Analysis.Matrix.Normed

/-! # A triangular criterion for incidence on a square ray -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open NormedSpace
open scoped Matrix.Norms.Elementwise

/-- A square ray approaches the orbit of a degree-one element exactly when a
conjugate agrees with that element in all strictly lower blocks. -/
def GradedIncidenceStatement : Prop :=
  ∀ {F E ι : Type} [NontriviallyNormedField F] [CompleteSpace F] [IsUltrametricDist F]
    [CharZero F] [NontriviallyNormedField E] [IsUltrametricDist E] [NormedAlgebra F E]
    [FiniteDimensional F E] [Fintype ι] [DecidableEq ι]
    (G : Subgroup (Matrix ι ι E)ˣ) (Y : Submodule F (Matrix ι ι E)) [MulAction G Y]
    [SMulCommClass G F Y] (e : OpenPartialHomeomorph Y G) (x : Y) (d : Module.End F Y)
    (β : LinearMap.BilinForm F Y) (l : ι → ℕ) (a : Fˣ →* G) (s : Fˣ),
    0 ∈ e.source → e 0 = 1 → (∀ z ∈ e.source, (e z).val.val = exp z.val) →
    (∀ (g : G) (y : Y), (g • y).val = g.val.val * y.val * (g⁻¹).val.val) →
    (∀ z, (d z).val = x.val * z.val - z.val * x.val) →
    (∀ z, (∀ y, β z y = 0) → z = 0) →
    (∀ (g : G) y z, β (g • y) (g • z) = β y z) → (∀ y z, β y (d z) = -β (d y) z) →
    (∀ t y i j, (a t • y : Y).val i j =
      ((t ^ (2 * l i) / t ^ (2 * l j) : Fˣ) : F) • y.val i j) →
    (∀ i j, x.val i j ≠ 0 → l i = l j + 1) →
    (∀ z, d z = 0 → ∀ i j, l i < l j → z.val i j = 0) →
    ‖(s : F)‖ < 1 → ∀ X : Y,
    x ∈ closure (Set.range (fun p : ℕ × G => (s ^ 2) ^ p.1 • (p.2⁻¹ • X))) ↔
      ∃ g : G, ∀ i j, l j < l i → (g • X).val i j = x.val i j

end Langlands.Endoscopy.Tempered
