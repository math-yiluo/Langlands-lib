import Langlands.Stabilization.Spectral.LeviParameterLines
import Langlands.Automorphic.GroupSchemeParabolicTangentStatement
import Langlands.Global.InfiniteAdelicSplitCartanStatement

/-! # Infinitesimal characters of tuples of twisted Levi restrictions -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct
open Langlands.RealReductive Langlands.Algebra.HarishChandra Langlands.Algebra.ComplexLieExtension
open Langlands.GroupScheme Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.Stabilization.Spectral

attribute [local instance 100] LieRing.ofAssociativeRing

/-- A list of ambient parameters of length linear in the dimension of a
space of tuples of twisted Levi restrictions works for every smooth twist. -/
def AdelicLeviParameterLinesStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G Q M V : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine G.X.left] [IsAffine Q.X.left] [LocallyOfFiniteType Q.X.hom] [IsAffine M.X.left]
    (q : Q ⟶ G) (iV : V ⟶ Q) (l : M ⟶ Q)
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ M),
    IsConnectedReductive G → IsParabolicSubgroup q →
    LeviSubgroup.IsGeometricUnipotentRadical iV → IsRationalLeviSubgroup l →
    IsMaximalTorus t → ∀ {d e : ℕ} (hsG : SmoothOfRelativeDimension d G.X.hom)
      (hsM : SmoothOfRelativeDimension e M.X.hom) (hcG : AdelicDifferentialCommutator F G hsG),
      let A := CommAlgCat.of F (InfiniteAdeleRing F)
      letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
      letI := smoothChartedSpace F G hsG
      letI := smoothLieGroup F G hsG
      letI : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
        (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
      letI := smoothChartedSpace F M hsM
      letI := smoothLieGroup F M hsM
      letI : LieGroup 𝓘(ℝ, smoothModel F e) (minSmoothness ℝ 3)
        (InfiniteAdelicGroupPoints F M) := LieGroup.of_le (n := ∞) (by simp)
      let L := AdelicComplexLieAlgebra F G hsG
      let N := AdelicComplexLieAlgebra F M hsM
      FiniteDimensional ℂ L ∧ LieAlgebra.HasCentralRadical ℂ L ∧
      ∃ (H : LieSubalgebra ℂ L) (s : H →ₗ[ℂ] N) (b : ℕ), IsSplitCartan H ∧
        H.toSubmodule = Submodule.span ℂ ((fun X => (1 : ℂ) ⊗ₜ[ℝ] X) '' curveTangents F hsG
          (Set.range (GroupScheme.affinePointsTarget (G := T.toGrp) (t ≫ l ≫ q) A))) ∧
        (∀ h, extendLieHom (pointTangentLieHom F hsM hsG (l ≫ q)) (s h) = (h : L)) ∧
        (∀ ξ : N →ₗ[ℂ] ℂ, (∀ Y Y' : N, ξ ⁅Y, Y'⁆ = 0) → ξ ≠ 0 → ξ.comp s ≠ 0) ∧
        ∀ (I : Type) (W : Submodule ℂ (I → InfinitePlotSmoothFunctions F M))
          [FiniteDimensional ℂ W], ∃ B : Finset (H →ₗ[ℂ] ℂ), B.card ≤ b * Module.finrank ℂ W ∧
          ∀ χ : InfiniteAdelicGroupPoints F M → ℂ, χ ∈ InfinitePlotSmoothFunctions F M →
            (∀ m n, χ (m * n) = χ m * χ n) → ∀ (f : I → InfinitePlotSmoothFunctions F G)
              (g : I → InfiniteAdelicGroupPoints F G) (c : AdelicEnvelopingCenter F G hsG → ℂ),
            (∀ i (v : InfiniteAdelicGroupPoints F V) x,
              (f i).val (V.affinePointsTarget (iV ≫ q) A v * x) = (f i).val x) →
            (∀ i z, plotSmoothCenterAction F G hsG hcG z (f i) = c z • f i) →
            ∀ u ∈ W, u ≠ 0 → (∀ i m, (u i).val m =
              χ m * (f i).val (M.affinePointsTarget (l ≫ q) A m * g i)) →
              ∃ ψ : AdelicEnvelopingCenter F G hsG →ₐ[ℂ] ℂ, (∀ z, ψ z = c z) ∧
                ∃ a ∈ B, IsHarishChandraParameter H
                  (a - (linear (identityDerivative F hsM χ)).comp s) ψ

end Langlands.Stabilization.Spectral
