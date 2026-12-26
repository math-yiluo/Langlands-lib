import Langlands.Endoscopy.Weighted.RootRefinement

/-! # Induction of the refined coefficients at individual roots -/

noncomputable section
open Classical

namespace Langlands.Endoscopy.Weighted.Unramified

universe t e f

/-- Indivisible source roots in the subgroup for the target root `a`,
omitting the directions with zero restriction. A strict divisor in the
ambient group can be absent from this subgroup. -/
def RootMultiples.firstOver {A B J K : Type} [Fintype A] [Fintype B]
    (D : RootMultiples B K) (E : RootMultiples A J) (p : B → A) (a : A) : Finset B :=
  Finset.univ.filter fun b => p b ∈ E.above a ∧
    ∀ c, p c ∈ E.above a → b ∈ D.above c → c = b

/-- Restriction partitions the source roots above `a` by indivisible roots
of its subgroup. The comparison of orders in each such subgroup and the
two triangular expansions imply induction at each exact root. -/
def RootCoefficientInductionStatement : Prop :=
  ∀ {A B J K : Type} [Fintype A] [Fintype B] [Fintype J] [Fintype K]
    (D : RootMultiples B K) (E : RootMultiples A J) (p : B → A),
    (∀ b c, c ∈ D.above b → p c ∈ E.above (p b)) →
    (∀ a, Set.InjOn D.ray ↑(D.firstOver E p a)) →
    (∀ a c, p c ∈ E.above a ↔ ∃! b : ↥(D.firstOver E p a), c ∈ D.above b.val) ∧
    ∀ {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [CharZero F]
      {W : Type f} [AddCommGroup W] [Module ℝ W] {V : Type e} [AddCommGroup V] [Module ℝ V]
      (π : W →ₗ[ℝ] V) (Y ρ : B → W) (X σ : A → V),
      D.Expansion Y ρ → E.Expansion X σ →
      (∀ a, PoleComparison F (fun _ : ↥(D.firstOver E p a) => ()) (fun _ => X a)
        (fun b => π (Y b.val))) →
      σ = rootSum p (π ∘ ρ)

end Langlands.Endoscopy.Weighted.Unramified
