import Langlands.Stabilization.Local.Weighted.Expansions.CyclicOrbit
import Langlands.Representation.Clifford.Coinduction

/-! # Multiplicity one by evaluation in a disjoint restriction -/

namespace Langlands.Stabilization.Local.Weighted.Expansions

open Representation CyclicOrbit

universe u v w

/-- Evaluation on a copy of `τ` factors through a single coordinate of its
restriction. It has an equivariant section, and the given map generates
the space of maps to the induced representation. -/
def CyclicReciprocityStatement : Prop :=
  ∀ {H : Type u} [Group H] [TopologicalSpace H] (K : Subgroup H)
    {V : Type v} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ K V),
    IsAdmissible σ → σ.IsIrreducible →
    ∀ {Y : Type w} [AddCommGroup Y] [Module ℂ Y] {τ : Representation ℂ H Y}
      (C : Decomposition (τ.comp K.subtype)) (T : τ.IntertwiningMap (σ.coind K.subtype)),
      T ≠ 0 →
      (∃ (j : Fin C.m) (A : (C.rep j).Equiv σ), ∀ y, (T y).val 1 = A (C.E y j)) ∧
      (∃ r : σ.IntertwiningMap (τ.comp K.subtype), ∀ v, (T (r v)).val 1 = v) ∧
      ∀ S : τ.IntertwiningMap (σ.coind K.subtype), ∃ c : ℂ, S = c • T

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.CyclicReciprocityStatement
