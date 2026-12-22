import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Units

/-! # Character extension in the compact quotient of X.9 -/

namespace Langlands.Stabilization.Local.CompactExtension

universe u v

/-- Character extension along a continuous homomorphism of compact abelian groups.
For a subgroup inclusion the kernel condition is automatic. -/
def Statement : Prop :=
  ∀ {G : Type u} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G]
    {H : Type v} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [T2Space H] (i : H →ₜ* G) (χ : H →ₜ* ℂˣ),
    (∃ ψ : G →ₜ* ℂˣ, ψ.comp i = χ) ↔ ∀ h, i h = 1 → χ h = 1

end Langlands.Stabilization.Local.CompactExtension
