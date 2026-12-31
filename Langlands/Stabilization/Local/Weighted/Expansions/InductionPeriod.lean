import Langlands.Stabilization.Local.Weighted.Expansions.CoinducedSplitting
import Langlands.Stabilization.Local.Weighted.Expansions.LeviOrbit

/-! # Counting the constituents by the first conjugation return -/

namespace Langlands.Stabilization.Local.Weighted.Expansions

open Representation CyclicOrbit

universe u v

/-- The size of a disjoint induction decomposition times the period
of the inducing representation equals the index. Every constituent
restricts with length equal to this period. -/
def InductionPeriodStatement : Prop :=
  ∀ {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (N : OpenSubgroup H)
    [N.toSubgroup.Normal] [N.toSubgroup.FiniteIndex] (δ : H),
    (∀ x : H, ∃ n : ℕ, x * (δ ^ n)⁻¹ ∈ N.toSubgroup) →
    ∀ {V : Type v} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ N.toSubgroup V),
    IsAdmissible σ → σ.IsIrreducible →
    ∀ C : Decomposition (σ.coind N.toSubgroup.subtype),
      ∃ ℓ : ℕ, 0 < ℓ ∧ C.m * ℓ = N.toSubgroup.index ∧
        (∀ j, repLength ((C.rep j).comp N.toSubgroup.subtype) = ℓ) ∧
        ∀ n : ℕ, ℓ ∣ n ↔ Nonempty (σ.Equiv
          (σ.comp (MulAut.conjNormal (H := N.toSubgroup) (δ ^ n)).toMonoidHom))

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.InductionPeriodStatement
