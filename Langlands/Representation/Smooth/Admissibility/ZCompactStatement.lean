import Langlands.Representation.Smooth.Admissibility.CentralSupport
import Langlands.Representation.Compact.NormalizedAverage

/-! # The Henniart–Vignéras admissibility criterion for Z-compact representations -/

namespace Langlands.ZCompact

open Compact Topology

universe u v w

/-- For all sufficiently small eligible compact open subgroups and every vector,
the averaged orbit has compact support modulo `Z`. -/
def IsZCompact {k : Type u} [Field k] {G : Type v} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {V : Type w} [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (hρ : IsSmooth ρ) (Z : Subgroup G) : Prop :=
  ∃ W ∈ 𝓝 (1 : G), ∀ J : OpenSubgroup G, (J : Set G) ⊆ W →
    ∀ (hc : IsCompact (J : Set G)) (ha : InvertibleProOrder k J.toSubgroup) (x : V),
      BoundedMod Z (fun g => normalizedAverage ρ hρ J.toSubgroup hc ha (ρ g x))

/-- The single-level dimension bound and Henniart–Vignéras, Proposition 3.8.
One compact open subgroup of invertible pro-order suffices for the global assertion. -/
def ZCompactAdmissibilityStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (V : Type w) [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (hρ : IsSmooth ρ), ρ.IsIrreducible →
    ∀ Z : Subgroup G, Z ≤ Subgroup.center G → IsClosed (Z : Set G) → AlmostFG Z →
      (∀ (J : OpenSubgroup G) (hc : IsCompact (J : Set G))
        (ha : InvertibleProOrder k J.toSubgroup) (x : V),
        Submodule.span k (Set.range fun g : G => ρ g x) = ⊤ →
        BoundedMod Z (fun g => normalizedAverage ρ hρ J.toSubgroup hc ha (ρ g x)) →
        FiniteDimensional k (fixedVectors ρ J.toSubgroup)) ∧
      ((∃ H : OpenSubgroup G, IsCompact (H : Set G) ∧ InvertibleProOrder k H.toSubgroup) →
        IsZCompact ρ hρ Z → IsAdmissible ρ)

end Langlands.ZCompact
