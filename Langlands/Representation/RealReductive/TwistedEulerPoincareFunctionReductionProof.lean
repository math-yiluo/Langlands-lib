import Langlands.Representation.RealReductive.ComplexGroupLefschetzComparisonProof
import Langlands.Representation.RealReductive.InnerTypeProof
import Langlands.Representation.RealReductive.Instances.GLComplexConnectedRealPointsProof
import Langlands.Representation.RealReductive.ComplexLefschetzScalarFunctionProof
import Langlands.Representation.RealReductive.ComplexLefschetzTestAddition
import Langlands.Representation.RealReductive.ComplexLefschetzWeylWeightsProof
import Langlands.Representation.RealReductive.InvolutionInvariantCasimirFormProof
import Langlands.Representation.RealReductive.IrreducibleGKInfinitesimalCharacterProof
import Langlands.Representation.RealReductive.SmoothInvolutionProof
import Langlands.Representation.RealReductive.TwistedCasimirTraceInductionProof
import Langlands.Representation.RealReductive.TwistedEulerPoincareFunctionReductionStatement

/-! # The common trace and orbital test for arbitrary finite-dimensional coefficients -/

noncomputable section

namespace Langlands.RealReductive

open Langlands.LinearLieGroup Langlands.Shimura Langlands.Shimura.ClozelRealPlace MeasureTheory Set
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] ClozelRealPlace.complexGroup_borelSpace
  ClozelRealPlace.quotientMeasurableSpace ClozelRealPlace.quotient_borelSpace
  RealReductiveGroup.maximalCompactMeasurableSpace RealReductiveGroup.maximalCompactBorelSpace

set_option autoImplicit false

universe w w₂

private theorem complexMatrix_isConnectedRealPoints (n : ℕ)
    (R : RealReductiveGroup (MatrixAlgebra n) (ComplexGroup n)) (hR : ∀ g, R.toUnits g = g) :
    R.IsConnectedRealPoints := by
  let M := Matrix (Fin n) (Fin n) ℂ
  let c : M →ₐ[ℝ] MatrixAlgebra n := (AlgEquiv.funUnique ℝ Unit M).symm.toAlgHom
  let e : MatrixAlgebra n ≃ₐ[ℝ] M := AlgEquiv.funUnique ℝ Unit M
  have hTop : R.toUnits.range = ⊤ :=
    (Subgroup.eq_top_iff' _).mpr fun g => ⟨g, hR g⟩
  have hHull : R.hull = ⊤ := top_le_iff.mp (hTop ▸ R.range_le)
  refine ⟨hTop.trans hHull.symm, ?_⟩
  let cUnits : Mˣ →* (MatrixAlgebra n)ˣ := Units.map c.toMonoidHom
  let f (g : (glComplex n).hull) : R.hull := ⟨cUnits g, by rw [hHull]; exact Subgroup.mem_top _⟩
  have hf : Continuous f :=
    ((Units.continuous_map (IsModuleTopology.continuous_of_linearMap c.toLinearMap)).comp
      continuous_subtype_val).subtype_mk _
  have hf₁ : f 1 = 1 := Subtype.ext cUnits.map_one
  intro p hp
  let q (x : M) := p (c x)
  have hq : q ∈ polynomialFunctions M := by
    induction hp using Algebra.adjoin_induction with
    | mem l hl =>
      obtain ⟨l, rfl⟩ := hl
      exact dual_mem_polynomialFunctions (l.comp c.toLinearMap)
    | algebraMap a => exact const_mem_polynomialFunctions a
    | add _ _ _ _ ha hb => exact Subalgebra.add_mem _ ha hb
    | mul _ _ _ _ ha hb => exact Subalgebra.mul_mem _ ha hb
  intro hzero g hg
  have hqZero : ∀ u ∈ connectedComponent (1 : (glComplex n).hull), q (u : Mˣ) = 0 := by
    intro u hu
    have hfu := hf.mapsTo_connectedComponent 1 hu
    rw [hf₁] at hfu
    exact hzero (f u) hfu
  have h := (glComplexConnectedRealPoints n).2 q hq hqZero (Units.map e.toMonoidHom g)
    (by rw [glComplex.hull_eq]; exact Subgroup.mem_top _)
  change p (e.symm (e (g : MatrixAlgebra n))) = 0 at h
  simpa only [AlgEquiv.symm_apply_apply] using h

set_option maxHeartbeats 1500000 in
theorem twistedEulerPoincareFunctionReduction (n : ℕ) :
    TwistedEulerPoincareFunctionReductionStatement.{w, w₂} n := by
  intro hM hP σ J hJ hσ R hR hdag dθ hdθ F hFd ρF dF hF θF hθF hθF₂ θFK hθFK μG hμG W hW
  have hInner := connectedRealPointsInnerType (MatrixAlgebra n) (ComplexGroup n) R
    (complexMatrix_isConnectedRealPoints n R hR)
  have hCenter (k : R.maximalCompact) : ∀ z ∈ R.envelopingCenter,
      R.envelopingAdjoint k z = z :=
    innerTypeEnvelopingCenter (MatrixAlgebra n) (ComplexGroup n) R hInner k
  have hComm (X : MatrixAlgebra n) : σ (R.dagger X) = R.dagger (σ X) := by
    rw [hdag, hdag, compactInvolution_apply_eq_star, compactInvolution_apply_eq_star]
    funext u
    cases u
    simp only [hσ, Pi.star_apply, star_mul, star_star, hJ, mul_assoc]
  let θ := σ.inverseUnits.toMonoidHom
  have hθ (g : ComplexGroup n) : R.toUnits (θ g) = (σ.units (R.toUnits g))⁻¹ := by
    rw [hR, hR]
    rfl
  obtain ⟨-, hTest, hBiFinite, hHaar⟩ := complexGroupLefschetzComparison.{w} n R hR hdag
  obtain ⟨μ, hμ, hmap, hTrace⟩ := hHaar μG hμG
  let : μ.IsHaarMeasure := hμ
  let : FiniteDimensional ℂ F.Space := hFd
  obtain ⟨τ, D, hτ, hτ₂, hD, -, hExp, -, -, -⟩ := smoothInvolution R σ hComm θ hθ
  have hτeq : τ.toMulEquiv = σ.inverseUnits := MulEquiv.ext hτ
  obtain ⟨B, hB, hBD⟩ := involutionInvariantCasimirForm R σ D.toLinearMap hD
  obtain ⟨N, Y, signs, hY⟩ := InfinitesimalBound.IsAdapted.exists (R := R)
  have hDagger (a : Fin N) : R.dagger (Y a : MatrixAlgebra n) = signs a • (Y a : MatrixAlgebra n) := by
    rcases hY.adapted a with ⟨ha, hp⟩ | ⟨ha, hk⟩
    · simpa only [ha, one_smul] using R.mem_pSpace.mp hp
    · simpa only [ha, neg_smul, one_smul] using R.mem_realKAlgebra.mp hk
  have hSigns (a : Fin N) : signs a * signs a = 1 := by
    rcases hY.sign a with h | h <;> simp [h]
  have hAdapted := B.isAdaptedBasis_of_lieTraceForm hB hY.orthonormal hDagger hSigns
  have hΩ := R.casimir_mem_envelopingCenter hY.orthonormal hDagger hSigns
  obtain ⟨-, E, -, hE, -⟩ := complexLefschetzWeylWeights n σ J hJ hσ
  have hL : dθ = D.toLinearMap.baseChange ℂ := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro z X
    have ht (Y : R.lieAlgebra) : z ⊗ₜ[ℝ] Y = z • ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [LinearMap.baseChange_tmul, ht X, map_smul, hdθ X (D X) (hD X), ← ht]
    rfl
  subst dθ
  let L := D.toLinearMap.baseChange ℂ
  have hExist : HasComplexLefschetzTest.{w} σ R L μ μG W
      (fun g => LinearMap.trace ℂ F.Space (F.action g ∘L θF).toLinearMap) := by
    refine twistedCasimirTraceInduction.{0, 0, w₂} R τ D.toLinearEquiv hExp B hBD Y signs hY
      hAdapted hΩ (HasComplexLefschetzTest.{w} σ R L μ μG W)
      (HasComplexLefschetzTest.zero σ R L μ μG W) (fun _ _ => HasComplexLefschetzTest.add)
      ?_ F hFd θF (by rw [hτeq]; exact hθF) hθF₂
    intro A hA T hT hT₂ z hz hχz
    let : FiniteDimensional ℂ A.Space := hA
    rw [hτeq] at hT
    let ρA := harishChandraKAction R A.toFrechet
    let dA := harishChandraLieAction R A.toFrechet
    have hHC := isHarishChandraModuleOf_harishChandra R A.toFrechet
    obtain ⟨φ, hs, hTrans, hn, he⟩ := complexLefschetzScalarFunction.{w,w₂} n σ J hJ hσ R hR hdag
      hComm hCenter (hM R) τ hτeq hτ₂ D.toLinearMap hD hExp E hE B hBD Y signs hY hAdapted hΩ
      A hA ρA dA hHC T hT hT₂ z hz hχz μ hμ μG hμG hmap W hW
    refine ⟨φ, hs, ?_, hn, he⟩
    rw [← lefschetzDensity_eq_trace_mul_factor R L A T]
    intro V hAdm hIrr hLength I hTwist IK hIK
    let ρ := harishChandraKAction R V.toFrechet
    let dπ := harishChandraLieAction R V.toFrechet
    have hV := isHarishChandraModuleOf_harishChandra R V.toFrechet
    obtain ⟨χ, hχ⟩ := irreducibleGKInfinitesimalCharacter R ρ dπ hV.2.2
      (isAdmissibleGKModule_of_isHarishChandraModuleOf hAdm hV) hIrr hCenter
    let TK := R.harishChandraRestrict A T.toLinearMap
    obtain ⟨e, he, hc⟩ := hP R σ hComm θ hθ L hdθ A hA ρA dA hHC T hT hT₂ TK (fun _ => rfl)
      V hAdm ρ dπ hV hLength I (fun g => ContinuousLinearMap.ext (hTwist.1 g))
      (ContinuousLinearMap.ext hTwist.2) IK hIK
    exact ⟨e, hTrans V hAdm ρ dπ hV χ hχ I (TensorProduct.map IK TK) e he hc, hc⟩
  obtain ⟨φ, hs, ha, hn, he⟩ := hExist
  rw [← lefschetzDensity_eq_trace_mul_factor R L F θF] at ha
  obtain ⟨hSmooth, hCompact⟩ := R.mem_smoothTestFunctions.mp φ.property.1
  refine ⟨φ, hTest φ hSmooth hCompact, hBiFinite φ (biKFiniteTestFunctions_span R φ), hs, ?_, hn, he⟩
  intro V hAdm ρ dπ hHC hLength I hI hI₂ IK hIK
  obtain ⟨e, he, hc⟩ := hP R σ hComm θ hθ L hdθ F hFd ρF dF hF θF hθF hθF₂ θFK hθFK
    V hAdm ρ dπ hHC hLength I hI hI₂ IK hIK
  exact ⟨e, he, (hTrace V φ I e).mp (lefschetzTraceTransfer R θ τ D hτ hτ₂ hExp F θF L
    (fun X => hdθ X (D X) (hD X)) μ φ ha V hAdm ρ dπ hHC hLength I hI hI₂ e hc)⟩

end Langlands.RealReductive
