import Langlands.Endoscopy.Transfer.Archimedean

/-! # Smooth tests under changes of auxiliary data -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ContDiff Manifold
namespace Langlands.Stabilization.Conventions
open Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Transfer.Archimedean
open scoped PointInstances
universe u

/-- Along a local lift of the second projection into the first extension,
the lift and the multiplier on its graph are smooth at the base point. -/
def HasSmoothAuxiliaryLifts {F : Type u} [RCLike F]
    {H J K V : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] [IsAffine J.X.left] [IsAffine K.X.left] [IsAffine V.X.left]
    {θ : H ≅ H} {φ : J ≅ J} {σ : K ≅ K} {ψ : V ≅ V}
    (E : Auxiliary θ φ) (B : Auxiliary σ ψ)
    (W U : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    [ChartedSpace W (rationalPoints J)] [ChartedSpace U (rationalPoints V)]
    (a : rationalPoints H ≃ₜ rationalPoints K)
    (w : rationalPoints J → rationalPoints V → ℂˣ) : Prop :=
  ∀ q, ∃ s : rationalPoints V → rationalPoints J,
    (∀ᶠ y in nhds q, a (E.project (s y)) = B.project y) ∧
    ContMDiffAt 𝓘(ℝ, U) 𝓘(ℝ, W) ∞ s q ∧
    ContMDiffAt 𝓘(ℝ, U) 𝓘(ℝ, ℂ) ∞ (fun y => (w (s y) y : ℂ)) q

/-- Support modulo the auxiliary torus, smooth change on tests and its contragredient. -/
def ArchAuxiliaryStatement : Prop :=
  ∀ {F : Type u} [RCLike F] {H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ} (S : StableData E)
    (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W] [ChartedSpace W (rationalPoints J)],
    (∀ f : rationalPoints J → ℂ, f ∈ auxiliaryTests S W ↔
      ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, ℂ) ∞ f ∧
      (∀ c p, f (p * E.includeCenter c) = f p * ((S.χ c)⁻¹ : ℂˣ).val) ∧
      ∃ L : Set (rationalPoints J), IsCompact L ∧
        ∀ p, f p ≠ 0 → ∃ c, E.includeCenter c * p ∈ L) ∧
    ∀ {K V : GroupScheme (Spec (CommRingCat.of F))}
      [IsAffine K.X.left] [IsAffine V.X.left]
      [LocallyOfFiniteType K.X.hom] [LocallyOfFiniteType V.X.hom]
      {σ : K ≅ K} {ψ : V ≅ V} {B : Auxiliary σ ψ} (T : StableData B)
      (U : Type u) [NormedAddCommGroup U] [NormedSpace ℝ U] [ChartedSpace U (rationalPoints V)]
      (a : rationalPoints H ≃ₜ rationalPoints K)
      (w : rationalPoints J → rationalPoints V → ℂˣ),
      (∀ p q, a (E.project p) = B.project q → ∀ c,
        w (E.includeCenter c * p) q = S.χ c * w p q) →
      (∀ p q, a (E.project p) = B.project q → ∀ c,
        w p (B.includeCenter c * q) = (T.χ c)⁻¹ * w p q) →
      HasSmoothAuxiliaryLifts E B W U a w →
      HasSmoothAuxiliaryLifts B E U W a.symm (fun q p => (w p q)⁻¹) →
      ∃! e : auxiliaryTests S W ≃ₗ[ℂ] auxiliaryTests T U,
        (∀ f p q, a (E.project p) = B.project q → (e f).val q = (w p q : ℂ) * f.val p) ∧
        ∃! d : Module.Dual ℂ (auxiliaryTests S W) ≃ₗ[ℂ] Module.Dual ℂ (auxiliaryTests T U),
          ∀ δ f, d δ (e f) = δ f

end Langlands.Stabilization.Conventions
