import Langlands.Representation.Clifford.Coinduction
import Langlands.Representation.Filtration.RepresentationLength
import Langlands.Representation.Smooth.Schur.Statement
import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Finite splitting and evaluation for the induction on the larger Levi -/

namespace Langlands.Stabilization.Local.Weighted.Expansions

open Representation

universe u v

/-- A simple admissible summand in a complex representation. -/
def SimpleSummand {H : Type u} [Group H] [TopologicalSpace H]
    {W : Type v} [AddCommGroup W] [Module ℂ W] {Q : Representation ℂ H W}
    (S : Subrepresentation Q) : Prop :=
  S.toRepresentation.IsIrreducible ∧ IsAdmissible S.toRepresentation

/-- The finite-index induced space is semisimple with a finite splitting.
Each simple summand maps onto the inducing space by evaluation at one.
The length after restriction counts the cosets with multiplicity. -/
def CoinducedSplittingStatement : Prop :=
  ∀ {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (N : OpenSubgroup H)
    [N.toSubgroup.Normal] [N.toSubgroup.FiniteIndex]
    {V : Type v} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ N.toSubgroup V),
    IsAdmissible σ → σ.IsIrreducible →
    let Q := σ.coind N.toSubgroup.subtype
    IsAdmissible Q ∧ IsSemisimpleRepresentation Q ∧
    repLength (Q.comp N.toSubgroup.subtype) = N.toSubgroup.index ∧
    ∃ (m : ℕ) (W : Fin m → Subrepresentation Q), 0 < m ∧
      iSupIndep (fun j => (W j).toSubmodule) ∧ (⨆ j, (W j).toSubmodule) = ⊤ ∧
      ∀ j, SimpleSummand (W j) ∧
        Function.Surjective (fun w : (W j).toSubmodule => w.val.val 1)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.CoinducedSplittingStatement
