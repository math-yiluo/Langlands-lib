import Langlands.Automorphic.GroupSchemeParabolicTangentStatement
import Langlands.Representation.RealReductive.InducedInfinitesimalCharacterStatement
import Langlands.TraceFormula.Ordinary.ParabolicCenterBound
import Langlands.TraceFormula.TwistedDiscrete.InducedHeightSection

/-! # Infinitesimal characters of pure exponents with bounded height sections -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Manifold ContDiff
open Langlands.RealReductive Langlands.Algebra.HarishChandra
open Langlands.GroupScheme Langlands.Global Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Global.AdelicGroupPoints Langlands.Automorphic.GroupSchemeFunctions
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Spectral

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The parameter of a radical-invariant central eigenfunction with a pure
normalized split exponent is a fixed linear embedding of the exponent plus
one of a bounded number of intercepts determined by the space of sections. -/
def HeightSectionParametersStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
    {d : ℕ} (hs : SmoothOfRelativeDimension d G.X.hom) (hc : AdelicDifferentialCommutator F G hs),
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hs
    letI := smoothLieGroup F G hs
    letI : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    let L := AdelicComplexLieAlgebra F G hs
    let E := RealCharacterDual F (fam.P J) →ₗ[ℝ] ℂ
    FiniteDimensional ℂ L ∧ LieAlgebra.HasCentralRadical ℂ L ∧
      ∃ (H : LieSubalgebra ℂ L) (D : E →ₗ[ℂ] (H →ₗ[ℂ] ℂ)) (b : ℕ),
        IsSplitCartan H ∧ Function.Injective D ∧
        ∀ {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p J) K)
          (W : Submodule ℂ (AdelicGroupPoints F G → ℂ)) [FiniteDimensional ℂ W],
          ∃ B : Finset (H →ₗ[ℂ] ℂ), B.card ≤ b * Module.finrank ℂ W ∧
            ∀ (φ : AdelicGroupPoints F G → ℂ) (ℓ : E) (c : AdelicEnvelopingCenter F G hs → ℂ),
              φ ≠ 0 → (∀ k, functionInfiniteSlice F G φ k ∈ InfinitePlotSmoothFunctions F G) →
              (∀ (u : AdelicGroupPoints F (fam.U J)) g,
                φ (map F (fam.U J) G (fam.iU J ≫ fam.p J) u * g) = φ g) →
              (∀ z k (h : functionInfiniteSlice F G φ k ∈ InfinitePlotSmoothFunctions F G),
                plotSmoothCenterAction F G hs hc z ⟨_, h⟩ = c z • ⟨_, h⟩) →
              (∀ x ∈ fam.positiveSplitComponent J, fam.normalizedAction J x φ =
                Complex.exp (ℓ (characterLog F (fam.P J) x)) • φ) →
              heightSection fam J hK φ 0 ∈ W →
              ∃ ψ : AdelicEnvelopingCenter F G hs →ₐ[ℂ] ℂ, (∀ z, ψ z = c z) ∧
                ∃ a ∈ B, IsHarishChandraParameter H (a + D ℓ) ψ

end Langlands.Stabilization.Spectral
