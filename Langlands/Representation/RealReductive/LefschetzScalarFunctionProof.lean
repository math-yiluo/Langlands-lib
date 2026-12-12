import Langlands.Representation.RealReductive.CartanTubeNeighborhoodProof
import Langlands.Representation.RealReductive.LefschetzScalarFunctionStatement
import Langlands.Representation.RealReductive.LefschetzScalarTestProof
import Langlands.Representation.RealReductive.SmoothInvolutionProof

/-! # Proof of the Lefschetz function construction for scalar infinitesimal characters -/

namespace Langlands.RealReductive

open Langlands.LinearLieGroup MeasureTheory Filter

set_option autoImplicit false

universe u v w w₂

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem lefschetzScalarFunction (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)] :
    LefschetzScalarFunctionStatement.{u, v, w, w₂} R := by
  intro hMultiplier hPrinciple s hs θ hθ hForm L hL F hFd ρF dF hF θF hθF hθF₂ θFK hθFK
    μ hμ W hW
  let _ : FiniteDimensional ℂ F.Space := hFd
  let _ : μ.IsHaarMeasure := hμ
  obtain ⟨σ, D, hσ, -, hD, -, hExp, -, -, -⟩ := smoothInvolution R s hs θ hθ
  obtain ⟨B, hB, hBD⟩ := hForm D.toLinearMap hD
  obtain ⟨N, Y, signs, hY⟩ := InfinitesimalBound.IsAdapted.exists (R := R)
  have hDagger (a : Fin N) : R.dagger (Y a : 𝔸) = signs a • (Y a : 𝔸) := by
    rcases hY.adapted a with ⟨ha, hp⟩ | ⟨ha, hk⟩
    · simpa only [ha, one_smul] using R.mem_pSpace.mp hp
    · simpa only [ha, neg_smul, one_smul] using R.mem_realKAlgebra.mp hk
  have hSigns (a : Fin N) : signs a * signs a = 1 := by
    rcases hY.sign a with h | h <;> simp [h]
  have hAdapted := B.isAdaptedBasis_of_lieTraceForm hB hY.orthonormal hDagger hSigns
  have hΩ := R.casimir_mem_envelopingCenter hY.orthonormal hDagger hSigns
  have hσs (g : G) : R.toUnits (σ.toMulEquiv g) = (s.units (R.toUnits g))⁻¹ := by
    rw [hσ g, hθ g]
  obtain ⟨M, _, hM₁, -, -, -, -, -, hM₃, hM₄⟩ :=
    hMultiplier σ (Or.inr ⟨s, hs, hσs⟩) D.toLinearMap hExp B hBD Y signs hAdapted hΩ μ hμ
  obtain ⟨ε, hε, hTube⟩ := cartanTubeNeighborhood R B W hW
  have hr : 0 < ε / 2 := half_pos hε
  let a : R.kFiniteDistributionAlgebra :=
    ⟨R.densityOperator (R.lefschetzDensity F θF L), (lefschetzDensityKFinite R F θF L).2⟩
  have hNormalize (χ : R.envelopingCenter →ₐ[ℂ] ℂ) :
      ∃ α : CasimirMultiplier, α.radius ≤ ε / 2 ∧
        α.transform (χ ⟨R.casimir Y signs, hΩ⟩) = 1 := by
    obtain ⟨α, ht, h1, -⟩ := hM₄ (χ ⟨R.casimir Y signs, hΩ⟩)
    obtain ⟨j, hj⟩ := (ht.eventually (gt_mem_nhds hr)).exists
    exact ⟨α j, le_of_lt hj, h1 j χ rfl⟩
  obtain ⟨α, hRadius, -, hTrace⟩ :=
    lefschetzScalarTest R Y signs hY hΩ μ F ρF dF hF θF L (fun β => M β a)
      (ε / 2) hr.le
      (fun V hAdm ρ dπ hHC χ hχ β T hT x y hy =>
        (hM₁ V hAdm ρ dπ hHC χ hχ β).1 a T hT x y hy)
      hNormalize
  let φ := M α a
  obtain ⟨hTest, U, hU, hTranslate⟩ := φ.property
  obtain ⟨hSmooth, hCompact⟩ := R.mem_smoothTestFunctions.mp hTest
  have hSpan := Submodule.span_le.mpr (Set.range_subset_iff.mpr hTranslate)
  let _ : FiniteDimensional ℂ U := Module.Finite.of_fg hU
  have := Submodule.finiteDimensional_of_le hSpan
  refine ⟨φ, hSmooth, hCompact, (hM₃ α a).trans (hTube α.radius ?_),
    Module.Finite.iff_fg.mp inferInstance, ?_⟩
  · rw [hRadius, abs_of_pos hr]
    exact half_lt_self hε
  · intro V hAdm ρ dπ hHC hLength χ hχ I hI hI₂ IK hIK
    obtain ⟨e, hep, hCompactTrace⟩ :=
      hPrinciple s hs θ hθ L hL F hFd ρF dF hF θF hθF hθF₂ θFK hθFK
        V hAdm ρ dπ hHC hLength I hI hI₂ IK hIK
    exact ⟨e, hep, hTrace V hAdm ρ dπ hHC χ hχ I _ e hep hCompactTrace⟩

end Langlands.RealReductive
