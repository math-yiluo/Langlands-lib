import Langlands.Endoscopy.Weighted.GradedLaw
import Langlands.Galois.Local.AbsoluteDefinitions

/-! # Changing the extremal weight in the order of a single wall -/

noncomputable section
open Classical

namespace Langlands.Endoscopy.Weighted.Unramified.RankOne

universe t

/-- The order attached to one polynomial vector. On vectors with nonzero
constant term the set in this definition is a singleton over a local field. -/
def GradedLaw.poleOrder {F : Type t} [Field F] {n : ℕ} (D : GradedLaw F n)
    {κ : Type} (f : κ → MvPolynomial (Fin n) F) : ℕ :=
  sInf {k : ℕ | Pole D.Δ (fun x j => MvPolynomial.eval x (f j)) k}

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F

/-- A nonnegative power of the vector norm taking values in field norms has
integral rescaled order. Any vector with that norm and a pole has this order. -/
def GradedOrderStatement : Prop :=
  ∀ {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {n : ℕ} (D : GradedLaw F n) {κ : Type} [Fintype κ] (f : κ → MvPolynomial (Fin n) F),
    (∃ j, MvPolynomial.eval 0 (f j) ≠ 0) →
    let v := fun x j => MvPolynomial.eval x (f j)
    Pole D.Δ v (D.poleOrder f) ∧
    ∀ r : ℝ, 0 ≤ r → (∀ x, ∃ z : F, ‖v x‖ ^ r = ‖z‖) →
      (∃ d : ℕ, (d : ℝ) = (D.poleOrder f : ℝ) * r) ∧
      ∀ {ι : Type} [Fintype ι] (g : (Fin n → F) → ι → F) (k : ℕ),
        Pole D.Δ g k → (∀ x, ‖g x‖ = ‖v x‖ ^ r) → (k : ℝ) = (D.poleOrder f : ℝ) * r

end Langlands.Endoscopy.Weighted.Unramified.RankOne
