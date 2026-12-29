import Langlands.Representation.Compact.InvertibleProOrder
import Langlands.Representation.Smooth.Definitions
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! # Smooth Maschke theorem for compact groups over a field -/

namespace Langlands.Compact.SmoothMaschke

open scoped MonoidAlgebra

universe uk uP uV uW

/-- Orbit finiteness consequences and complete reducibility, with equivariant splittings. -/
def SmoothMaschkeStatement : Prop :=
  ∀ (k : Type uk) [Field k] (P : Type uP) [Group P] [TopologicalSpace P]
    [IsTopologicalGroup P] [CompactSpace P] (V : Type uV) [AddCommGroup V] [Module k V]
    (ρ : Representation k P V), IsSmooth ρ →
    (ρ.IsIrreducible → FiniteDimensional k V) ∧
    (FiniteDimensional k V → ∃ N : OpenNormalSubgroup P,
      Finite (P ⧸ N.toSubgroup) ∧ DiscreteTopology (P ⧸ N.toSubgroup) ∧
      Continuous (QuotientGroup.mk' N.toSubgroup) ∧
      ∃ τ : Representation k (P ⧸ N.toSubgroup) V, ρ = τ.comp (QuotientGroup.mk' N.toSubgroup)) ∧
    (InvertibleProOrder k P →
      IsSemisimpleModule k[P] ρ.asModule ∧
      (∀ S : Subrepresentation ρ,
        ∃ r : ρ.IntertwiningMap S.toRepresentation, ∀ x : S.toSubmodule, r x = x) ∧
      (∀ (W : Type uW) [AddCommGroup W] [Module k W] (σ : Representation k P W)
        (q : ρ.IntertwiningMap σ), Function.Surjective q →
          ∃ s : σ.IntertwiningMap ρ, Function.RightInverse s q))

end Langlands.Compact.SmoothMaschke
