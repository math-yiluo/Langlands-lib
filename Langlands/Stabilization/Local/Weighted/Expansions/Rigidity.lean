import Langlands.Stabilization.Local.Weighted.Expansions.Lattice
import Langlands.Endoscopy.Weighted.LogGermRigidity

/-! # Equivalence of logarithmic germs and separation of a single lattice class -/

open Filter Topology Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u

/-- II.3.1(1). The factors need not be independent. -/
def ProductSavingStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)) (d : Torus F I → ℝ), IsRadius d →
    ∀ (f : Torus F I → ℂ), Equivalent S d f 0 →
    ∀ (n : ℕ) (α : Fin n → I → ℤ), (∀ i, α i ∈ S) → Equivalent S d (monomial α * f) 0

/-- II.3.1(2). A bound for any representative determines its almost everywhere germ. -/
def GermUniquenessStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)), 0 ∉ S → ∀ d : Torus F I → ℝ, IsRadius d →
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝 1, d a ≤ C * coordinateRadius a) →
    ∀ f, germ F I f ∈ (logSpan F S).map (germ F I) → Equivalent S d f 0 → germ F I f = 0

/-- II.3.1(3), including residue characteristics two, three and five. -/
def ClassSeparationStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (I : Type) [Fintype I]
    (S : Finset (I → ℤ)), 0 ∉ S → ∀ d : Torus F I → ℝ, IsRadius d →
    (∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝 1, d a ≤ C * coordinateRadius a) →
    ∀ n : ℕ, 0 < n → ∀ J ∈ classes S n, ∀ f, germ F I f ∈ U F S n J →
    ∀ c : ℂ, Equivalent S d f (fun _ => c) → germ F I f = 0 ∧ c = 0

/-- The three analytic properties of II.3.1 in split coordinates. -/
def RigidityStatement : Prop :=
  ProductSavingStatement.{u} ∧ GermUniquenessStatement.{u} ∧ ClassSeparationStatement.{u}

end Langlands.Stabilization.Local.Weighted.Expansions
