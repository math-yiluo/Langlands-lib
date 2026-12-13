import Langlands.Representation.Exponents.CentralDecompositionAlgebra
import Langlands.Representation.Archimedean.AdmissibleGKSchur
import Langlands.Representation.RealReductive.CartanTubeNeighborhoodProof
import Langlands.Representation.RealReductive.CasimirMultiplierInterpolationProof
import Langlands.Representation.RealReductive.InvolutionInvariantCasimirFormProof
import Langlands.Representation.RealReductive.LefschetzCasimirVanishingProof
import Langlands.Representation.RealReductive.LefschetzDensityTraceComparisonProof
import Langlands.Representation.RealReductive.LefschetzFunctionCasimirReductionStatement
import Langlands.Representation.RealReductive.LefschetzTraceTransfer
import Langlands.Representation.RealReductive.SmoothInvolutionProof

/-! # The Lefschetz reduction using only scalar action of the Casimir -/

namespace Langlands.RealReductive

open Langlands.Analysis.OperatorIdeals Langlands.LinearLieGroup MeasureTheory Filter
open scoped TensorProduct

set_option autoImplicit false

universe u v w w₂

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open Langlands.Archimedean

/-- The spectrum in a finite-dimensional algebra is detected by characters of the
commutative source. Factor through the quotient by the kernel before taking a residue field. -/
theorem exists_character_of_mem_spectrum_image {A T : Type*} [CommRing A] [Algebra ℂ A]
    [Ring T] [Algebra ℂ T] [FiniteDimensional ℂ T] (f : A →ₐ[ℂ] T) (a : A) (z : ℂ)
    (hz : z ∈ spectrum ℂ (f a)) : ∃ χ : A →ₐ[ℂ] ℂ, χ a = z := by
  let I := RingHom.ker f
  let g : A ⧸ I →ₐ[ℂ] T := Ideal.kerLiftAlg f
  have hg : Function.Injective g := Ideal.kerLiftAlg_injective f
  have : FiniteDimensional ℂ (A ⧸ I) := FiniteDimensional.of_injective g.toLinearMap hg
  let q := Ideal.Quotient.mkₐ ℂ I
  have hn : algebraMap ℂ (A ⧸ I) z - q a ∈ nonunits (A ⧸ I) := by
    intro hu
    have h := hu.map g
    rw [map_sub, g.commutes] at h
    exact spectrum.mem_iff.mp hz h
  obtain ⟨m, hm, ha⟩ := exists_max_ideal_of_mem_nonunits hn
  obtain ⟨ψ, hψ⟩ := Langlands.CentralDecomposition.exists_algHom_ker_eq (K := ℂ) m
  rw [← hψ, RingHom.mem_ker, map_sub, ψ.commutes, sub_eq_zero] at ha
  exact ⟨ψ.comp q, ha.symm⟩

/-- Schur's lemma for the adapted Casimir needs compact invariance of this operator alone. -/
theorem irreducibleGK_casimir_scalar (R : RealReductiveGroup 𝔸 G)
    {N : ℕ} (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) (s : Fin N → ℝ)
    (hY : InfinitesimalBound.IsAdapted Y s) (hΩ : R.casimir Y s ∈ R.envelopingCenter)
    {E : Type w} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ρ : Representation ℂ R.maximalCompact E)
    (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ E)
    (hGK : R.IsGKModule ρ dπ) (hAdm : IsAdmissibleGKModule ρ)
    (hIrr : IsIrreducibleGKModule ρ dπ) :
    ∃ c : ℂ, UniversalEnvelopingAlgebra.lift ℂ dπ (R.casimir Y s) =
      algebraMap ℂ (Module.End ℂ E) c := by
  refine hIrr.exists_eq_algebraMap_of_commute hAdm hGK.1 hGK.2.1
    (UniversalEnvelopingAlgebra.lift ℂ dπ (R.casimir Y s)) ?_ ?_
  · intro k
    apply LinearMap.ext
    intro x
    rw [R.lift_casimir]
    exact (InfinitesimalBound.casimirOp_commute (ρ := ρ) (π := dπ) hY hGK.2.2.2 k x).symm
  · intro X
    apply Commute.symm
    have h := congrArg (UniversalEnvelopingAlgebra.lift ℂ dπ)
      ((Subalgebra.mem_center_iff.mp hΩ) (UniversalEnvelopingAlgebra.ι ℂ X))
    change dπ X * _ = _ * dπ X
    simpa only [map_mul, UniversalEnvelopingAlgebra.lift_ι_apply] using h

set_option maxHeartbeats 1000000 in
theorem lefschetzFunctionCasimirReduction (R : RealReductiveGroup 𝔸 G)
    [MeasurableSpace (⊤ : Subgroup G)] [BorelSpace (⊤ : Subgroup G)] :
    LefschetzFunctionCasimirReductionStatement.{u, v, w, w₂} R := by
  intro hReg hMultiplier hPrinciple s hs θ hθ L hL F hFd ρF dF hF θF hθF hθF₂ θFK hθFK
    μ hμ W hW
  let _ : FiniteDimensional ℂ F.Space := hFd
  let _ : μ.IsHaarMeasure := hμ
  obtain ⟨σ, D, hσ, hσ₂, hD, -, hExp, -, -, -⟩ := smoothInvolution R s hs θ hθ
  obtain ⟨B, hB, hBD⟩ := involutionInvariantCasimirForm R s D.toLinearMap hD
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
  obtain ⟨_, -, -, -, -, -, -, -, -, hM₄⟩ :=
    hMultiplier σ (Or.inr ⟨s, hs, hσs⟩) D.toLinearMap hExp B hBD Y signs hAdapted hΩ μ hμ
  obtain ⟨ε, hε, hTube⟩ := cartanTubeNeighborhood R B W hW
  have hr : 0 < ε / 2 := half_pos hε
  let density := R.lefschetzDensity F θF L
  have hDensity := lefschetzDensityKFinite R F θF L
  classical
  let Ω : R.envelopingCenter := ⟨R.casimir Y signs, hΩ⟩
  let P := spectrum ℂ (UniversalEnvelopingAlgebra.lift ℂ dF Ω.val)
  have : FiniteDimensional ℂ F.toFrechet.Space := hFd
  have hP : P.Finite := Module.End.finite_spectrum _
  obtain ⟨α, hRadius, hα⟩ := casimirMultiplierInterpolation hP.toFinset (ε / 2) hr.le (by
    intro c hc
    let : CommRing R.envelopingCenter := inferInstanceAs
      (CommRing (Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra)))
    obtain ⟨χ, hχ⟩ := exists_character_of_mem_spectrum_image
      ((UniversalEnvelopingAlgebra.lift ℂ dF).comp R.envelopingCenter.val) Ω c
      (hP.mem_toFinset.mp hc)
    obtain ⟨β, ht, h1, -⟩ := hM₄ c
    obtain ⟨j, hj⟩ := (ht.eventually (gt_mem_nhds hr)).exists
    exact ⟨β j, le_of_lt hj, by rw [← hχ]; exact h1 j χ hχ⟩)
  obtain ⟨φ, hsupp, hAction⟩ := hReg B Y signs hAdapted hΩ μ hμ density hDensity.1 hDensity.2 α
  obtain ⟨hSmooth, hCompact⟩ := R.mem_smoothTestFunctions.mp φ.property.1
  have hSupport : tsupport (φ : G → ℂ) ⊆ W := by
    refine hsupp.trans (hTube α.radius ?_)
    rw [hRadius, abs_of_pos hr]
    exact half_lt_self hε
  refine ⟨φ, hSmooth, hCompact, hSupport, biKFiniteTestFunctions_span R φ, ?_⟩
  have ha : IrreducibleTraceAgreement.{u,v,w} R θ μ φ density := by
    intro V hAdm hIrr hLength I hTwist IK hIK
    let ρ := harishChandraKAction R V.toFrechet
    let dπ := harishChandraLieAction R V.toFrechet
    have hHC := isHarishChandraModuleOf_harishChandra R V.toFrechet
    let : NormedAddCommGroup V.toFrechet.Space := inferInstanceAs (NormedAddCommGroup V.Space)
    let : InnerProductSpace ℂ V.toFrechet.Space := inferInstanceAs (InnerProductSpace ℂ V.Space)
    obtain ⟨c, hc⟩ := irreducibleGK_casimir_scalar R Y signs hY hΩ ρ dπ hHC.2.2
      (isAdmissibleGKModule_of_isHarishChandraModuleOf hAdm hHC) hIrr
    obtain ⟨e, he, hCompactTrace⟩ :=
      hPrinciple s hs θ hθ L hL F hFd ρF dF hF θF hθF hθF₂ θFK hθFK
        V hAdm ρ dπ hHC hLength I (fun g => ContinuousLinearMap.ext (hTwist.1 g))
        (ContinuousLinearMap.ext hTwist.2) IK hIK
    have hValue : α.transform c * e = e := by
      by_cases h : c ∈ P
      · rw [hα c (hP.mem_toFinset.mpr h), one_mul]
      · have hZero := lefschetzCasimirVanishing R Y signs hY ρ dπ ρF dF
          hHC.2.2.2.2.2 hF.2.2.2.2.2 c hc h L (TensorProduct.map IK θFK) e he
        rw [hZero, mul_zero]
    have hCont : Continuous (φ : G → ℂ) := by
      let _ := moduleNormedRing 𝔸
      let _ := moduleNormedAlgebra 𝔸
      let _ := R.expChartedSpace
      exact hSmooth.continuous
    have ht := lefschetzDensityTraceComparison R V hAdm μ density φ hDensity.1.1
      hCont hCompact I (α.transform c) e hCompactTrace (hAction V hAdm ρ dπ hHC c hc)
    rw [hValue] at ht
    exact ⟨e, ht, hCompactTrace⟩
  intro V hAdm ρ dπ hHC hLength I hI hI₂ IK hIK
  obtain ⟨e, he, hTrace⟩ := hPrinciple s hs θ hθ L hL F hFd ρF dF hF θF hθF hθF₂ θFK hθFK
    V hAdm ρ dπ hHC hLength I hI hI₂ IK hIK
  exact ⟨e, he, lefschetzTraceTransfer R θ σ D hσ hσ₂ hExp F θF L
    (fun X => hL X (D X) (hD X)) μ φ ha V hAdm ρ dπ hHC hLength I hI hI₂ e hTrace⟩

end Langlands.RealReductive
