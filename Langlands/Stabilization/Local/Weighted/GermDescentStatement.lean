import Langlands.Stabilization.Local.Weighted.WeightedTransfer

/-! # Descent of the endoscopic germ through the sum of transfers -/

open Filter Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted Langlands.Endoscopy.Weighted.OrbitalGerm

universe u v w x y

namespace Langlands.Stabilization.Local.Weighted

/-- MW II.2.6(5)–(7). The filter `H` describes the allowed nearby decompositions.
Local surjectivity is the inclusion `F ≤ map transferSum H`. -/
def GermDescentLaws : Prop :=
  ∀ (A B : Tests.{u,v}) (W : Type w) [Group W] [TopologicalSpace W]
    (ι : Type x) [Fintype ι] (E : ι → WeightedTransfer A W)
    (Y : Type y) [TopologicalSpace Y] (p : B.Index → Y) (C : Set Y), C.Finite →
    ∀ (F : Filter (Dist A)) (H : Filter (∀ i, Dist (E i).target))
      (K : ∀ i, Filter (Dist (E i).target)),
      let transferSum := fun δ : ∀ i, Dist (E i).target => ∑ i, (E i).transfer.dualMap (δ i)
      F ≤ map transferSum H → (∀ i, Tendsto (fun δ => δ i) H (K i)) →
      ∀ (I P : Dist A →ₗ[ℂ] Dist B) (J Q h : ∀ i, Dist (E i).target →ₗ[ℂ] Dist B),
        (∀ i, WeightedExpansion (E i).target B (K i) p C (J i) (Q i) (h i)) →
        (∀ᶠ δ in H, I (transferSum δ) = ∑ i, J i (δ i)) →
        (∀ᶠ δ in H, P (transferSum δ) = ∑ i, Q i (δ i)) →
        let g := weightedProjection A B p C I P
        let value := fun δ : ∀ i, Dist (E i).target => ∑ i, h i (δ i)
        WeightedExpansion A B F p C I P g ∧
        ∀ [FiniteDimensional ℂ (LocalTests B (regularNear B p C))],
          (∀ᶠ δ in H, value δ = g (transferSum δ)) ∧
          (∃ S ∈ H, ∀ δ ∈ S, ∀ δ' ∈ S, transferSum δ = transferSum δ' → value δ = value δ') ∧
          (∀ g' : Dist A →ₗ[ℂ] Dist B, WeightedExpansion A B F p C I P g' → g' =ᶠ[F] g) ∧
          ((∀ i, ∀ᶠ δ in K i, h i δ = 0) → weightedShalika A B F p C I P = 0)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.GermDescentLaws
