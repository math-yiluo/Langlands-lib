import Langlands.Endoscopy.Weighted.KostantGalois
import Langlands.Endoscopy.Weighted.GeometricLie

/-! # Contraction of a rational Kostant slice for a Galois-stable pinning -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Filter Weighted
open scoped _root_.CategoryTheory.MonObj _root_.Topology RationalLie GeometricLie

universe u i j

private local instance affineBaseChange {F K : Type u} [Field F] [Field K] [Algebra F K]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom M.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj M).X.hom := by
  change IsAffineHom (Limits.pullback.snd M.X.hom (algebraBaseMap F K))
  infer_instance

set_option maxHeartbeats 1600000 in
/-- The lowering vector and a single contracting family of rational points
work simultaneously for all rational Kostant values. -/
def RationalKostantRayStatement : Prop :=
  ∀ (F K : Type u) [Field F] [TopologicalSpace F] [IsTopologicalRing F]
    [Field K] [Algebra F K] [IsGalois F K]
    (M : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom M.X.hom]
    [LocallyOfFiniteType M.X.hom] (P : GaloisPinningData F K M)
    [IsAffineHom P.torus.toGrp.X.hom],
    (∀ σ : K ≃ₐ[F] K, KostantGalois.PreservesPinning σ P) → GoodCharacteristic K P.base →
    let V := RationalLie.Space M
    let J := fun y : V => (Lie.kernelBaseChangeLinearEquiv F K M K).symm
      (GeometricLie.extend K M y).val
    ∃ (x : V) (α : Fˣ → rationalPoints M),
      J x = principalMinus P.toSplitPinning ∧
      (∀ x' : V, J x' = principalMinus P.toSplitPinning → x' = x) ∧
      ∀ [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul F V] (s : Fˣ),
        Tendsto (fun n : ℕ => ((s : F) ^ 2) ^ n) atTop (𝓝 0) →
        ∀ y : V, InKostantSlice P.toSplitPinning (J y) →
        Tendsto (fun n : ℕ => (s ^ 2) ^ n • (α (s ^ n) • y)) atTop (𝓝 x) ∧
        ∀ {I : Type i} {Z : Type j} (X : I → V) (χ : V → Z) (b : Z) (i₀ : I),
          χ y = b → (∀ z, χ z = b → ∃ i, ∃ g : rationalPoints M, g⁻¹ • X i = z) →
          (∀ i, x ∈ closure (Set.range
            (fun q : ℕ × rationalPoints M => (s ^ 2) ^ q.1 • (q.2⁻¹ • X i))) ↔ i = i₀) →
          ∃ g : rationalPoints M, g • X i₀ = y

end Langlands.Endoscopy.Tempered
