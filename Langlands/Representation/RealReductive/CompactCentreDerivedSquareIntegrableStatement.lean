import Langlands.Representation.RealReductive.CompactCentreDerivedProductStatement

/-! # Square-integrability in the compact-centre derived product -/

open MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- In the compact-centre derived product, existence of a square-integrable irreducible
unitary Hilbert representation is equivalent to existence of one on the derived group
for a compatible Haar measure. Square integrability is tested on all Hilbert coefficients. -/
def CompactCentreDerivedSquareIntegrableStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  Nonempty (CompactCentreDerivedProduct R) →
  ∀ [MeasurableSpace G] [BorelSpace G] [MeasurableSpace (commutator G)]
    [BorelSpace (commutator G)] (μ : Measure G), μ.IsHaarMeasure →
    ∃ ν : Measure (commutator G), ν.IsHaarMeasure ∧
      ((∃ π : HilbertRepresentation.{v, w} G, π.IsIrreducible ∧ π.IsUnitary ∧
        ∀ x y, MemLp (fun g => ⟪x, π.action g y⟫_ℂ) 2 μ) ↔
        (∃ σ : HilbertRepresentation.{v, w} (commutator G), σ.IsIrreducible ∧ σ.IsUnitary ∧
          ∀ x y, MemLp (fun d => ⟪x, σ.action d y⟫_ℂ) 2 ν))

end Langlands.RealReductive
