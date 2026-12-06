import Langlands.Shimura.PEL.HarrisTemperedCohomologyVanishingInputs
import Langlands.Shimura.PEL.HarrisEnvelopingCentre
import Langlands.Representation.Archimedean.CompactEnvelopingTests
import Langlands.Representation.Archimedean.FormalAdjointCommutant
import Langlands.Representation.Archimedean.JacquetFunctionalCenter
import Langlands.Shimura.Unitary.FiniteAdelicCompactOpenLevels
import Langlands.Shimura.Unitary.KottwitzOrbitalCentralizer
import Langlands.Shimura.PEL.HarrisKottwitzCohomologyFiniteness

/-! # Infinitesimal character on the Harris finite part -/

noncomputable section

open Algebra NumberField Langlands.Archimedean Topology MeasureTheory
open scoped TensorProduct Matrix.Norms.Operator ContDiff Langlands.Shimura.KottwitzLocal

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

universe u v w h

attribute [local instance 100] LieRing.ofAssociativeRing

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E] [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [Ring A] [Algebra E A] [Algebra F A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}

set_option maxHeartbeats 600000 in
private theorem compactAction_mul_envelopingAction (P : RealRepresentation.{u,v,w,h} D C)
    (k : D.archimedeanCentralizer C) (a : D.EnvelopingAlgebra) :
    P.compactAction k * envelopingAction P.lie a =
      envelopingAction P.lie (D.envelopingAdjoint k.1 a) * P.compactAction k := by
  induction a using InfinitesimalCharacter.envInduction with
  | algebraMap r =>
    simp only [AlgHom.commutes]
    exact (Algebra.commutes r (P.compactAction k)).symm
  | ι x =>
    rw [CentralSimpleUnitaryData.envelopingAdjoint_ι, JacquetCenter.envelopingAction_ι,
      JacquetCenter.envelopingAction_ι]
    exact LinearMap.ext (P.isGKModule.2.2.2 k x)
  | mul a b ha hb =>
    simp only [map_mul]
    rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
  | add a b ha hb =>
    simp only [map_add, mul_add, add_mul, ha, hb]

private theorem exists_central_eigenvector (P : RealRepresentation.{u,v,w,h} D C)
    (z : D.EnvelopingAlgebra) (hz : z ∈ Subalgebra.center ℂ D.EnvelopingAlgebra)
    {v : P.finitePart.toSubmodule} (hv : v ≠ 0) :
    ∃ (c : ℂ) (x : P.finitePart.toSubmodule), x ≠ 0 ∧ envelopingAction P.lie z x = c • x := by
  apply InfinitesimalCharacter.exists_eigenvector_of_commute P.compactAction P.isGKModule.1
    P.isGKModule.2.1 (isAdmissibleGKModule_compactAction D C P) _ _ hv
  intro k
  simpa only [D.envelopingAdjoint_eq_of_mem_centre C k.1 z hz] using
    compactAction_mul_envelopingAction P k z

section AlgebraModel

set_option hygiene false in
local notation "G" => D.rationalInvolution.Points ℝ
local notation "M" => (E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ
local notation "B" => M × ℝ

/-- Matrix and multiplier coordinates in the units of a finite-dimensional real algebra. -/
private def realGroupUnits (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ) : G →* Bˣ :=
  MulEquiv.prodUnits.symm.toMonoidHom.comp
    (((Units.mapEquiv (D.realMatrixEquiv C).toMulEquiv).prodCongr
      (MulEquiv.refl ℝˣ)).toMonoidHom.comp (D.rationalInvolution.baseChange ℝ).similitudes.subtype)

private theorem isClosedEmbedding_realGroupUnits :
    IsClosedEmbedding (realGroupUnits C) := by
  let : Module.Finite ℚ A := D.finite_rat
  let : TopologicalSpace (ℝ ⊗[ℚ] A) := moduleTopology ℝ (ℝ ⊗[ℚ] A)
  let : ContinuousAdd (ℝ ⊗[ℚ] A) := IsModuleTopology.toContinuousAdd ℝ _
  let : IsModuleTopology ℝ M := isModuleTopologyOfFiniteDimensional
  let e : (ℝ ⊗[ℚ] A) ≃ₜ* M :=
    { (D.realMatrixEquiv C).toMulEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap (D.realMatrixEquiv C).toLinearMap
      continuous_invFun :=
        IsModuleTopology.continuous_of_linearMap (D.realMatrixEquiv C).symm.toLinearMap }
  let eu := (Units.mapContinuousMulEquiv e).toHomeomorph.prodCongr (Homeomorph.refl ℝˣ)
  have hclosed := D.rationalInvolution.isClosed_baseChange_similitudes ℝ
  exact Homeomorph.prodUnits.symm.isClosedEmbedding.comp
    (eu.isClosedEmbedding.comp hclosed.isClosedEmbedding_subtypeVal)

private def realGroupAlgebra (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ) : G →* B :=
  (Units.coeHom B).comp (realGroupUnits C)

private theorem isEmbedding_realGroupAlgebra : IsEmbedding (realGroupAlgebra C) :=
  Units.isOpenEmbedding_val.isEmbedding.comp isClosedEmbedding_realGroupUnits.isEmbedding

private theorem continuous_realGroupAlgebra :
    @Continuous G B inferInstance
      (inferInstance : NormedRing B).toMetricSpace.toUniformSpace.toTopologicalSpace
      (realGroupAlgebra C) :=
  isEmbedding_realGroupAlgebra.continuous

private theorem contDiff_realGroupAlgebra_pointsExp (X : D.realLieAlgebra) :
    ContDiff ℝ 1 (fun t : ℝ => realGroupAlgebra C (D.pointsExp C (t • X))) := by
  let ν := (D.rationalInvolution.baseChange ℝ).lieMultiplier D.injective_algebraMap_real
  change ContDiff ℝ 1 (fun t : ℝ =>
    (D.realMatrixEquiv C (D.realExp C (t • (X : ℝ ⊗[ℚ] A))),
      Real.exp (ν (t • X))))
  simp only [D.realMatrixEquiv_realExp C, map_smul, smul_eq_mul]
  have he : ContDiff ℝ 1 (NormedSpace.exp : M → M) :=
    (show AnalyticOnNhd ℝ _ Set.univ from fun y _ => NormedSpace.exp_analytic y).contDiff
  exact (he.comp (contDiff_id.smul contDiff_const)).prodMk
    (Real.contDiff_exp.comp (contDiff_id.mul contDiff_const))

private theorem continuous_pointsExp_smul (X : D.realLieAlgebra) :
    Continuous (fun t : ℝ => D.pointsExp C (t • X)) :=
  isEmbedding_realGroupAlgebra.continuous_iff.mpr (contDiff_realGroupAlgebra_pointsExp X).continuous

omit [IsScalarTower E F A] in
/-- The multiplier of a similitude is determined by its algebra coordinate. -/
private theorem realPoints_ext {g k : G}
    (heq : (g.1.1 : ℝ ⊗[ℚ] A) = (k.1.1 : ℝ ⊗[ℚ] A)) : g = k := by
  have hg := ((D.rationalInvolution.baseChange ℝ).mem_similitudes_iff g.1).mp g.2
  have hk := ((D.rationalInvolution.baseChange ℝ).mem_similitudes_iff k.1).mp k.2
  rw [heq] at hg
  exact Subtype.ext (Prod.ext (Units.ext heq)
    (Units.ext (D.injective_algebraMap_real (hg.symm.trans hk))))

private theorem pointsExp_smul_inv (X : D.realLieAlgebra) (t : ℝ) :
    (D.pointsExp C (t • X))⁻¹ = D.pointsExp C (t • (-X)) := by
  apply realPoints_ext
  rw [smul_neg]
  rfl

private theorem pointsExp_smul_mul (g : G) (X : D.realLieAlgebra) (t : ℝ) :
    D.pointsExp C (t • X) * g = g * D.pointsExp C (t • D.realAdjoint g⁻¹ X) := by
  apply realPoints_ext
  change D.realExp C ((t • X : D.realLieAlgebra) : ℝ ⊗[ℚ] A) * (g.1.1 : ℝ ⊗[ℚ] A) =
    (g.1.1 : ℝ ⊗[ℚ] A) *
      D.realExp C ((t • D.realAdjoint g⁻¹ X : D.realLieAlgebra) : ℝ ⊗[ℚ] A)
  rw [← map_smul (D.realAdjoint g⁻¹), D.realExp_realAdjoint C]
  change _ = (g.1.1 : ℝ ⊗[ℚ] A) *
    ((↑(g.1.1⁻¹) * D.realExp C ((t • X : D.realLieAlgebra) : ℝ ⊗[ℚ] A)) * ↑g.1.1)
  rw [mul_assoc, Units.mul_inv_cancel_left]

section Transfer

open CompactEnvelopingTests

variable (P : RealRepresentation.{u,v,w,h} D C)
  (μ : Measure G) [T2Space G] [IsTopologicalGroup G] [IsFiniteMeasureOnCompacts μ]
  [μ.IsMulRightInvariant]

set_option hygiene false in
local notation "T" => (fun f : Kernel (realGroupAlgebra C) =>
  f.operator continuous_realGroupAlgebra P.continuous_action μ)

private theorem transfer_real_generator (f : Kernel (realGroupAlgebra C)) (X : D.realLieAlgebra) :
    ∃ k : Kernel (realGroupAlgebra C), ∀ (g : G) (v : P.finitePart.toSubmodule),
      T k (P.action g (v : P.Space)) =
        T f (P.action g (P.lie ((1 : ℂ) ⊗ₜ[ℝ] D.realAdjoint g⁻¹ X) v : P.Space)) := by
  let p := fun t : ℝ => D.pointsExp C (t • (-X))
  have hp : Continuous p := continuous_pointsExp_smul (-X)
  have h0 : p 0 = 1 := by simp [p, D.pointsExp_zero C]
  have hs : ContDiff ℝ 1 (fun t => realGroupAlgebra C (p t)) := contDiff_realGroupAlgebra_pointsExp (-X)
  refine ⟨f.rightDerivative p hp h0 hs, ?_⟩
  intro g v
  have hcurve (t : ℝ) :
      P.action (p t)⁻¹ (P.action g (v : P.Space)) =
        P.action g (P.action (D.pointsExp C (t • D.realAdjoint g⁻¹ X)) (v : P.Space)) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
    rw [show (p t)⁻¹ = D.pointsExp C (t • X) by
      simpa only [p, neg_neg] using pointsExp_smul_inv (C := C) (-X) t, pointsExp_smul_mul]
  have hderiv : HasDerivAt (fun t => P.action (p t)⁻¹ (P.action g (v : P.Space)))
      (P.action g (P.lie ((1 : ℂ) ⊗ₜ[ℝ] D.realAdjoint g⁻¹ X) v : P.Space)) 0 := by
    simp only [hcurve]
    exact ((P.action g).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0
      (P.differentiates (D.realAdjoint g⁻¹ X) v)
  exact (f.operator_orbitDerivative continuous_realGroupAlgebra
    P.continuous_action p hp h0 hs _ _ hderiv).symm

/-- In the translated orbit, the enveloping action moves to the test function with
the inverse adjoint action on the vector. -/
private theorem transfer_enveloping (f : Kernel (realGroupAlgebra C)) (a : D.EnvelopingAlgebra) :
    ∃ k : Kernel (realGroupAlgebra C), ∀ (g : G) (v : P.finitePart.toSubmodule),
      T k (P.action g (v : P.Space)) =
        T f (P.action g (envelopingAction P.lie (D.envelopingAdjoint g⁻¹ a) v : P.Space)) := by
  induction a using InfinitesimalCharacter.envInduction generalizing f with
  | algebraMap c =>
    refine ⟨c • f, ?_⟩
    intro g v
    simp only [Kernel.operator_smul, AlgHom.commutes, Module.algebraMap_end_apply,
      Submodule.coe_smul, map_smul, smul_apply]
  | ι x =>
    simp only [D.envelopingAdjoint_ι, JacquetCenter.envelopingAction_ι]
    induction x using TensorProduct.inductionOn with
    | tmul c X =>
      obtain ⟨k, hk⟩ := transfer_real_generator P μ f X
      refine ⟨c • k, ?_⟩
      intro g v
      have hscale : c ⊗ₜ[ℝ] D.realAdjoint g⁻¹ X =
          c • ((1 : ℂ) ⊗ₜ[ℝ] D.realAdjoint g⁻¹ X) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      simp only [Kernel.operator_smul, smul_apply, hk, D.complexAdjoint_tmul, hscale, map_smul,
        LinearMap.smul_apply, Submodule.coe_smul]
    | add x y hx hy =>
      obtain ⟨k, hk⟩ := hx
      obtain ⟨l, hl⟩ := hy
      refine ⟨k + l, ?_⟩
      intro g v
      simp only [Kernel.operator_add, add_apply, hk, hl, map_add, LinearMap.add_apply,
        Submodule.coe_add]
  | mul a b ha hb =>
    obtain ⟨k, hk⟩ := ha f
    obtain ⟨l, hl⟩ := hb k
    refine ⟨l, ?_⟩
    intro g v
    simp only [hl, hk, map_mul, Module.End.mul_apply]
  | add a b ha hb =>
    obtain ⟨k, hk⟩ := ha f
    obtain ⟨l, hl⟩ := hb f
    refine ⟨k + l, ?_⟩
    intro g v
    simp only [Kernel.operator_add, add_apply, hk, hl, map_add, LinearMap.add_apply,
      Submodule.coe_add]

private theorem infinitesimalCharacter_of_compactTests [μ.IsOpenPosMeasure] :
    HasInfinitesimalCharacter P.lie := by
  intro z hz
  by_cases hv : ∃ v : P.finitePart.toSubmodule, v ≠ 0
  swap
  · push Not at hv
    refine ⟨0, LinearMap.ext (fun v => ?_)⟩
    simp [hv v]
  obtain ⟨v, hv⟩ := hv
  obtain ⟨c, x, hx, hcx⟩ := exists_central_eigenvector P z hz hv
  let orbit := Set.range fun g : G => P.action g (x : P.Space)
  let W := Submodule.span ℂ orbit
  have hdense : Dense (W : Set P.Space) := by
    apply FormalAdjointCommutant.dense_of_invariant P.action P.irreducible W
    · intro g w hw
      have hW : W ≤ W.comap (P.action g).toLinearMap := by
        apply Submodule.span_le.mpr
        rintro _ ⟨k, rfl⟩
        refine Submodule.subset_span ⟨g * k, ?_⟩
        change P.action (g * k) (x : P.Space) = P.action g (P.action k (x : P.Space))
        rw [map_mul, mul_apply_eq_comp]
      exact hW hw
    · have hmem : (x : P.Space) ∈ W := Submodule.subset_span ⟨1, by simp⟩
      intro hbot
      apply hx
      apply Subtype.ext
      change (x : P.Space) = 0
      simpa only [hbot, Submodule.mem_bot] using hmem
  refine ⟨c, LinearMap.ext (fun v => ?_)⟩
  rw [Module.algebraMap_end_apply]
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply eq_zero_of_all_operators (μ := μ) (realGroupUnits C) isClosedEmbedding_realGroupUnits
    P.continuous_action
  intro f
  change T f _ = 0
  obtain ⟨k, hk⟩ := transfer_enveloping P μ f z
  simp only [D.envelopingAdjoint_eq_of_mem_centre C _ z hz] at hk
  have heq : T k = c • T f := by
    apply ContinuousLinearMap.ext_on hdense
    rintro _ ⟨g, rfl⟩
    simp only [hk, hcx, Submodule.coe_smul, map_smul, smul_apply]
  have h := hk 1 v
  simp only [map_one, one_apply_eq_self, heq, smul_apply] at h
  simpa only [map_sub, Submodule.coe_smul, map_smul] using sub_eq_zero.mpr h.symm

end Transfer

/-- Every central enveloping element acts by a scalar on the Harris finite part. -/
theorem harrisFinitePartInfinitesimalCharacter
    (D : CentralSimpleUnitaryData E F A n)
    {Φ : (E →+* ℝ) → (F →+* ℂ)}
    (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ) :
    HarrisFinitePartInfinitesimalCharacterStatement.{u,v,w,h} D C := by
  intro _ P _
  let : Module.Finite ℚ A := D.finite_rat
  let : LocallyCompactSpace (D.rationalInvolution.Points ℝ) :=
    D.rationalInvolution.points_locallyCompactSpace ℝ
  let : T2Space (D.rationalInvolution.Points ℝ) := D.rationalInvolution.points_t2Space ℝ
  exact infinitesimalCharacter_of_compactTests P
    (Measure.haar : Measure (D.rationalInvolution.Points ℝ)).inv

end AlgebraModel

end Langlands.Shimura.KottwitzReal
