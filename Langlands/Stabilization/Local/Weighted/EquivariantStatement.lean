import Langlands.Stabilization.Local.Weighted.Equivariant

/-! # Almost compact extension of the weighted difference -/

open Langlands.HarmonicAnalysis Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Weighted

universe u v w a b c d

/-- MW II.1.6, the quotient recursion and its finite-height extension criterion. -/
def EquivariantLaws : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (A : Type v) [AddCommGroup A] (D : HeightChart G A) (ι : Type w) (O : OrbitalChart D ι)
    (V : Type a) [AddCommGroup V] [Module ℂ V] (Λ : Type b) [Fintype Λ]
    (L : Λ → Tests.{c,d}) (J : V →ₗ[ℂ] Distribution G)
    (φ : ∀ l, SchwartzBruhat G →ₗ[ℂ] (L l).Q) (I : ∀ l, V →ₗ[ℂ] Dist (L l))
    (h : ∀ γ, O.compact.kernel ≤ LinearMap.ker (weightedDifference J φ I γ)),
    let T := equivariantWeighted O J φ I h
    (∀ γ f, T γ (O.compact.classOf f) = J γ f - ∑ l, I l γ (φ l f)) ∧
    (∀ [IsEmpty Λ] γ f, T γ (O.compact.classOf f) = J γ f) ∧
    ((∀ γ, FiniteHeights D (weightedDifference J φ I γ)) ↔
      ∃! U, ExtendsWeighted O T U) ∧
    ∀ U, ExtendsWeighted O T U → ∀ γ (S : Finset A),
      (∀ f : SchwartzBruhat G, (∀ y ∈ S, D.compactCut (HeightChart.point y) f = 0) →
        weightedDifference J φ I γ f = 0) →
      ∀ x : O.almost.Q, U γ x = T γ (∑ y ∈ S, O.component y x)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.EquivariantLaws
