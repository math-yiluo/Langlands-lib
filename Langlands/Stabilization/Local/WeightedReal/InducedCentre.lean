import Langlands.Endoscopy.MW.WeilPullback
import Langlands.GroupScheme.AlgebraicFundamentalGroupCentralTorusStatement

/-! # Central Weil classes under extension by an induced real torus -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedReal
open AlgebraicFundamentalGroup Endoscopy Endoscopy.Cover

/-- MW V.2.1 (5) and the fixed-point lifting used to prove it, for any Weil
map into the absolute Galois group of the real field. -/
def InducedCentreStatement : Prop :=
  ∀ (Z : CommGroupScheme (Spec (CommRingCat.of ℝ))) (hZ : IsInducedTorus Z)
    (H G : GroupScheme (Spec (CommRingCat.of ℝ)))
    (hH : IsConnectedReductive H) (hG : IsConnectedReductive G)
    (i : Z.toGrp ⟶ H) (p : H ⟶ G),
    IsClosedSubgroup i → IsCentral i →
    RelativeRoot.IsFppfQuotient (SubgroupFunctor.range i) p →
    ∀ (W : Type) [Group W] [TopologicalSpace W]
      (ρ : W →ₜ* (AlgebraicClosure ℝ ≃ₐ[ℝ] AlgebraicClosure ℝ)),
      (∀ χ : AnalyticDual (fundamentalGroupGalois ℝ Z.toGrp (AlgebraicClosure ℝ)
          hZ.isTorus.isConnectedReductive_of_fieldSplitting),
        (∀ w, ρ w • χ = χ) →
        ∃ y : AnalyticDual (fundamentalGroupGalois ℝ H (AlgebraicClosure ℝ) hH),
          (∀ w, ρ w • y = y) ∧
          MW.analyticPull (MW.inducedMap hZ.isTorus.isConnectedReductive_of_fieldSplitting hH i) y = χ) ∧
      ∀ a b : MW.CentralParameters ρ hG,
        MW.SameParameter ρ (MW.pullParameter ρ hH hG p a) (MW.pullParameter ρ hH hG p b) ↔
          MW.SameParameter ρ a b

end Langlands.Stabilization.Local.WeightedReal
