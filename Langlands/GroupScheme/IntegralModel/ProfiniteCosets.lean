import Langlands.GroupScheme.GaloisPointRational
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-! # Integral cosets under a profinite action on coefficients -/

namespace Langlands.GroupScheme.IntegralModel

open _root_.AlgebraicGeometry CategoryTheory GaloisPointComparison
open scoped CategoryTheory.MonObj

universe u v

/-- If the coefficient action is continuous on each scalar and the integer
ring has open image, every point returns to its integral coset on an open
normal subgroup and under a positive power of each group element. -/
def ProfiniteCosetsStatement : Prop :=
  ∀ (F L : Type u) [Field F] [Field L] [Algebra F L]
    [TopologicalSpace L] [IsTopologicalRing L]
    (Δ : Type v) [Group Δ] [TopologicalSpace Δ] [IsTopologicalGroup Δ]
    [CompactSpace Δ] [ZeroDimensionalSpace Δ] (ρ : Δ →* Gal(L/F)),
    (∀ a : L, Continuous (fun δ => ρ δ a)) →
    ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
      [LocallyOfFiniteType G.X.hom] (R : Type u) [CommRing R] [IsDomain R]
      [Algebra R L] [IsFractionRing R L], IsOpen (Set.range (algebraMap R L)) →
      ∀ (M : IntegralModel R L (baseChanged F L G))
        (x : rationalPoints (baseChanged F L G)),
        (∃ H : OpenNormalSubgroup Δ, ∀ δ ∈ H,
          x⁻¹ * rationalConjugate F L G (ρ δ) x ∈ M.integralPoints) ∧
        ∀ δ : Δ, ∃ n : ℕ, 0 < n ∧
          x⁻¹ * (rationalConjugate F L G (ρ δ))^[n] x ∈ M.integralPoints

end Langlands.GroupScheme.IntegralModel
