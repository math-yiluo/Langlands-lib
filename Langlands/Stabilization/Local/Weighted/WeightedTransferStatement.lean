import Langlands.Stabilization.Local.Weighted.WeightedTransfer

/-! # Transfer of the maximal and proper Levi terms in weighted expansions -/

open Filter Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm

universe u v w x y z

namespace Langlands.Stabilization.Local.Weighted

/-- The transfer and subtraction steps of MW II.2.4–6. The proper sums
are written before the regrouping over the intermediate Levi data. -/
def WeightedTransferLaws : Prop :=
  ∀ (A B : Tests.{u,v}) (W : Type w) [Group W] [TopologicalSpace W]
    (ι : Type x) [Fintype ι] (E : ι → WeightedTransfer B W) (F : Filter (Dist A))
    (Y : Type y) [TopologicalSpace Y] (p : B.Index → Y) (C : Set Y), C.Finite →
    ∀ (Z : ι → Type z) [∀ i, TopologicalSpace (Z i)]
      (q : ∀ i, (E i).target.Index → Z i) (U : ∀ i, Set (Z i)),
      (∀ i, (U i).Finite) →
      (∀ i, RowsNear (E i).rows (regularNear B p C) (regularNear (E i).target (q i) (U i))) →
      (∀ i, Detects (E i).target (regularNear (E i).target (q i) (U i)) (E i).rows.regular) →
      ∀ (S R h : ∀ i, Dist A →ₗ[ℂ] Dist (E i).target),
        (∀ i, WeightedExpansion A (E i).target F (q i) (U i) (S i) (R i) (h i)) →
        (∀ m, WeightedExpansion A B F p C (endoscopicWeighted E m S)
          (endoscopicWeighted E m R) (endoscopicWeighted E m h)) ∧
        (∀ h' : ∀ i, Dist A →ₗ[ℂ] Dist (E i).target, (∀ i, h i =ᶠ[F] h' i) →
          ∀ m, endoscopicWeightedGerm E F m h = endoscopicWeightedGerm E F m h') ∧
        ∀ (I P g : Dist A →ₗ[ℂ] Dist B), WeightedExpansion A B F p C I P g →
          WeightedExpansion A B F p C (stableWeighted E I S)
            (stableWeighted E P R) (stableWeighted E g h) ∧
          (∀ (g' : Dist A →ₗ[ℂ] Dist B) (h' : ∀ i, Dist A →ₗ[ℂ] Dist (E i).target),
            g =ᶠ[F] g' → (∀ i, h i =ᶠ[F] h' i) →
            stableWeightedGerm E F g h = stableWeightedGerm E F g' h') ∧
          ((∀ᶠ δ in F, g δ = 0) → (∀ i, ∀ᶠ δ in F, h i δ = 0) →
            stableWeightedGerm E F g h = 0 ∧ ∀ m, endoscopicWeightedGerm E F m h = 0)

end Langlands.Stabilization.Local.Weighted

#check Langlands.Stabilization.Local.Weighted.WeightedTransferLaws
