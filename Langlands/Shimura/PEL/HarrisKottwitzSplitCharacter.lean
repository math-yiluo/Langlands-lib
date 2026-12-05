import Langlands.Shimura.Coefficients.ComplexCoefficientCurveJets
import Langlands.Shimura.PEL.HarrisKottwitzNormOneInfinitesimal
import Langlands.Shimura.Unitary.SimilitudeCentralScalarDerivative
import Langlands.Shimura.Unitary.SimilitudeScalarProduct
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # The common derivative of the Harris split-centre characters -/

noncomputable section

open NumberField Algebra
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open AlgebraInvolution hiding map_one

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => (σ).Points ℝ
local notation "B" => (ℝ ⊗[ℚ] A)
local notation "ν" => ((σ).baseChange ℝ).lieMultiplier D.injective_algebraMap_real
local notation "Z" => splitCentreLieGenerator D C

private def scalarDirection : D.realLieAlgebra :=
  ⟨1, 2, by rw [AlgebraInvolution.apply_one, Algebra.algebraMap_eq_smul_one, two_smul]⟩

omit [IsScalarTower E F A] in
private theorem multiplier_scalarDirection : ν (scalarDirection D) = 2 := by
  apply lieMultiplier_eq
  change (1 : B) + ((σ).baseChange ℝ) 1 = _
  rw [AlgebraInvolution.apply_one, Algebra.algebraMap_eq_smul_one, two_smul]

private theorem complexify_scalarDirection : (1 : ℂ) ⊗ₜ[ℝ] scalarDirection D = Z := by
  apply (D.complexLieChartEquiv C).injective
  change D.complexLieChartEquiv C ((1 : ℂ) ⊗ₜ[ℝ] scalarDirection D) =
    D.complexLieChartEquiv C Z
  rw [D.complexLieChartEquiv_tmul, one_smul, splitCentreLieGenerator, LieEquiv.apply_symm_apply,
    multiplier_scalarDirection, Complex.ofReal_ofNat]
  change HarrisLieAlgebra.mk 2 (D.realMatrixEquiv C 1) = _
  rw [map_one]
  rfl

private theorem pointsExp_scalarDirection (t : ℝ) :
    D.pointsExp C (t • scalarDirection D) = scalarPoint σ (positiveRealScalarExp t).val := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change D.realExp C (t • (1 : B)) = algebraMap ℝ B (Real.exp t)
    rw [← Algebra.algebraMap_eq_smul_one, D.realExp_algebraMap]
  · apply Units.ext
    change Real.exp (ν (t • scalarDirection D)) = Real.exp t ^ 2
    rw [map_smul, multiplier_scalarDirection, smul_eq_mul, mul_two, Real.exp_add, pow_two]

private theorem hasDerivAt_realExp (c : ℝ) :
    HasDerivAt (fun t : ℝ => (Real.exp (t * c) : ℂ)) (c : ℂ) 0 := by
  simpa using (((hasDerivAt_id (0 : ℝ)).mul_const c).exp).ofReal_comp

private def expCurve (c : ℝ) : ComplexCoefficientCurve :=
  ⟨_, (hasDerivAt_realExp c).differentiableAt⟩

private def expCurveUnit : ComplexCoefficientCurveˣ where
  val := expCurve 1
  inv := expCurve (-1)
  val_inv := Subtype.ext (funext fun t => by
    change (↑(Real.exp (t * 1)) : ℂ) * ↑(Real.exp (t * -1)) = 1
    rw [← Complex.ofReal_mul, ← Real.exp_add, mul_one, mul_neg, mul_one, add_neg_cancel,
      Real.exp_zero, Complex.ofReal_one])
  inv_val := Subtype.ext (funext fun t => by
    change (↑(Real.exp (t * -1)) : ℂ) * ↑(Real.exp (t * 1)) = 1
    rw [← Complex.ofReal_mul, ← Real.exp_add, mul_neg, mul_one, neg_add_cancel,
      Real.exp_zero, Complex.ofReal_one])

private theorem jet_expCurveUnit :
    ComplexCoefficientCurve.jet expCurveUnit.val = 1 + (DualRing.eps : DualRing ℂ) := by
  apply DualRing.ext
  · simp [expCurveUnit, expCurve]
  · simp only [ComplexCoefficientCurve.snd_jet, DualRing.snd_add, DualRing.snd_one,
      DualRing.snd_eps, zero_add]
    exact_mod_cast (hasDerivAt_realExp 1).deriv

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]

local notation "ξ" => (ℂ ⊗[L] W)
local notation "σL" => (σ).baseChange L
local notation "T" => (ℂ ⊗[L] (L ⊗[ℚ] A))

private def scalarCurvePoint : (σL).Points ComplexCoefficientCurve :=
  ((σL).baseChange ComplexCoefficientCurve).scalarSimilitude expCurveUnit

omit [IsScalarTower E F A] in
private theorem eval_scalarCurvePoint (t : ℝ) :
    (σL).pointsMap ((ComplexCoefficientCurve.eval t).restrictScalars L) (scalarCurvePoint D) =
      (σ).towerPoints L ℂ ((σ).pointsMap ((Algebra.ofId ℝ ℂ).restrictScalars ℚ)
        (scalarPoint σ (positiveRealScalarExp t).val)) := by
  let e := (ComplexCoefficientCurve.eval t).restrictScalars L
  let j := (Algebra.ofId ℝ ℂ).restrictScalars ℚ
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change changeCoefficients e (algebraMap ComplexCoefficientCurve _ expCurveUnit.val) =
      towerMap L ℂ (changeCoefficients j (algebraMap ℝ B (Real.exp t)))
    rw [changeCoefficients_scalar, changeCoefficients_scalar, towerMap_scalar]
    congr 1
    change (Real.exp (t * 1) : ℂ) = (Real.exp t : ℂ)
    rw [mul_one]
  · apply Units.ext
    change e (expCurveUnit.val ^ 2) = j (Real.exp t ^ 2)
    rw [map_pow, map_pow]
    congr 1
    change (Real.exp (t * 1) : ℂ) = (Real.exp t : ℂ)
    rw [mul_one]

omit [IsScalarTower E F A] in
private theorem complexTowerLie_scalarDirection :
    (D.complexTowerLie L ((1 : ℂ) ⊗ₜ[ℝ] scalarDirection D) : T) = 1 := by
  change towerMap L ℂ (D.complexLieLinear ((1 : ℂ) ⊗ₜ[ℝ] scalarDirection D)) = 1
  rw [D.complexLieLinear_tmul, one_smul]
  change towerMap L ℂ (changeCoefficients ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) (1 : B)) = 1
  rw [map_one, map_one]

omit [IsScalarTower E F A] in
private theorem jet_scalarCurvePoint :
    (σL).pointsMap (ComplexCoefficientCurve.jet.restrictScalars L) (scalarCurvePoint D) =
      (σL).tangentPoint (D.complexTowerLie L ((1 : ℂ) ⊗ₜ[ℝ] scalarDirection D) : T)
        (((σL).baseChange ℂ).lieMultiplier (D.injective_algebraMap_complex L)
          (D.complexTowerLie L ((1 : ℂ) ⊗ₜ[ℝ] scalarDirection D)))
        (((σL).baseChange ℂ).add_apply_eq_lieMultiplier (D.injective_algebraMap_complex L)
          (D.complexTowerLie L ((1 : ℂ) ⊗ₜ[ℝ] scalarDirection D))) := by
  let J := ComplexCoefficientCurve.jet.restrictScalars L
  let X := D.complexTowerLie L ((1 : ℂ) ⊗ₜ[ℝ] scalarDirection D)
  have hX : (X : T) = 1 := complexTowerLie_scalarDirection D
  have hν : ((σL).baseChange ℂ).lieMultiplier (D.injective_algebraMap_complex L) X = 2 := by
    apply lieMultiplier_eq
    rw [hX, AlgebraInvolution.apply_one, Algebra.algebraMap_eq_smul_one, two_smul]
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change changeCoefficients J (algebraMap ComplexCoefficientCurve _ expCurveUnit.val) =
      1 + (DualRing.eps : DualRing ℂ) • dualInclusion (X : T)
    rw [changeCoefficients_scalar, show J expCurveUnit.val =
      ComplexCoefficientCurve.jet expCurveUnit.val from rfl, jet_expCurveUnit, hX]
    change _ = 1 + (DualRing.eps : DualRing ℂ) • changeCoefficients _ (1 : T)
    rw [map_one, ← Algebra.algebraMap_eq_smul_one, map_add, map_one]
  · apply Units.ext
    change J (expCurveUnit.val ^ 2) = 1 +
      ((σL).baseChange ℂ).lieMultiplier (D.injective_algebraMap_complex L) X • DualRing.eps
    rw [map_pow, show J expCurveUnit.val =
      ComplexCoefficientCurve.jet expCurveUnit.val from rfl, jet_expCurveUnit, hν]
    simp only [pow_two, add_mul, mul_add, mul_one, one_mul, DualRing.eps_mul_eps, add_zero,
      two_smul, add_assoc]

variable (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

private theorem hasDerivAt_pair_scalarExp (x : ξ) (ℓ : ξ →ₗ[ℂ] ℂ) :
    HasDerivAt (fun t : ℝ =>
        ℓ (D.coefficientRepresentation ρ (scalarPoint σ (positiveRealScalarExp t).val) x))
      (ℓ (D.coefficientLie ρ Z x)) 0 := by
  let c := (Algebra.ofId ℂ ComplexCoefficientCurve).restrictScalars L
  let z := ρ.act ComplexCoefficientCurve (scalarCurvePoint D) (c.toLinearMap.rTensor W x)
  have he (t : ℝ) : ((ComplexCoefficientCurve.eval t).restrictScalars L).toLinearMap.rTensor W
      (c.toLinearMap.rTensor W x) = x := by
    rw [← LinearMap.rTensor_comp_apply]
    exact LinearMap.rTensor_id_apply W ℂ x
  have hj : (ComplexCoefficientCurve.jet.restrictScalars L).toLinearMap.rTensor W
      (c.toLinearMap.rTensor W x) = dualIncl W x := by
    rw [← LinearMap.rTensor_comp_apply]
    have hc : (ComplexCoefficientCurve.jet.restrictScalars L).toLinearMap.comp c.toLinearMap =
        (DualRing.inl (R := L) (S := ℂ)).toLinearMap := by
      apply LinearMap.ext
      intro s
      exact ComplexCoefficientCurve.jet.commutes s
    rw [hc, rTensor_inl_eq_dualIncl]
  have hEval (t : ℝ) :
      ((ComplexCoefficientCurve.eval t).restrictScalars L).toLinearMap.rTensor W z =
        D.coefficientRepresentation ρ (scalarPoint σ (positiveRealScalarExp t).val) x := by
    rw [← ρ.naturality, he, eval_scalarCurvePoint, D.coefficientRepresentation_apply]
  have hJet : (ComplexCoefficientCurve.jet.restrictScalars L).toLinearMap.rTensor W z =
      dualIncl W x + dualEps W (D.coefficientLie ρ Z x) := by
    rw [← ρ.naturality, hj, jet_scalarCurvePoint, D.act_tangentPoint_coefficientLie,
      complexify_scalarDirection D C]
  simpa only [hEval, hJet, map_add, dualSnd_dualIncl, dualSnd_dualEps, zero_add] using
    ComplexCoefficientCurve.hasDerivAt_tensorEval z ℓ

private def expCharacter (χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ)
    (t : ℝ) : ℂ :=
  χ (scalarCentral σ (positiveRealScalarExp t).val)

variable (χ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ)

omit [IsScalarTower E F A] in
private theorem expCharacter_zero : expCharacter D χ 0 = 1 := by
  have hz : scalarCentral σ (positiveRealScalarExp 0).val = 1 := by
    rw [positiveRealScalarExp_zero]
    exact Subtype.ext ((scalarPoint σ).map_one)
  rw [expCharacter, hz, map_one, Units.val_one]

private theorem coefficientDualLie_expCharacter (hirr : IsIrreducibleCoefficient D ρ)
    (hχ : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ) :
    ∃ c : ℂ, HasDerivAt (expCharacter D χ) c 0 ∧ coefficientDualLie D ρ Z = (-c) • 1 := by
  let π : Representation ℂ ((σL).Points ℂ) ξ :=
    LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp (ρ.act ℂ)
  have := (Representation.irreducible_iff_isSimpleModule_asModule π).mp hirr
  let : Nontrivial ξ := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ ((σL).Points ℂ)) π.asModule
  obtain ⟨x, hx⟩ := exists_ne (0 : ξ)
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℂ hx
  let c := ℓ (D.coefficientLie ρ Z x)
  have hcurve (y : ξ) (k : ξ →ₗ[ℂ] ℂ) (t : ℝ) :
      k (D.coefficientRepresentation ρ (scalarPoint σ (positiveRealScalarExp t).val) y) =
        expCharacter D χ t * k y := by
    rw [show D.coefficientRepresentation ρ (scalarPoint σ (positiveRealScalarExp t).val) y =
      expCharacter D χ t • y from hχ (scalarCentral σ (positiveRealScalarExp t).val) y,
      map_smul, smul_eq_mul]
  have hc : HasDerivAt (expCharacter D χ) c 0 :=
    (hasDerivAt_pair_scalarExp D C ρ x ℓ).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => by
        have ht := hcurve x ℓ t
        rw [hℓ, mul_one] at ht
        exact ht.symm)
  have hLie : D.coefficientLie ρ Z = c • 1 := by
    apply LinearMap.ext
    intro y
    change D.coefficientLie ρ Z y = c • y
    by_contra hn
    obtain ⟨k, hk⟩ := Module.Projective.exists_dual_ne_zero ℂ (sub_ne_zero.mpr hn)
    have hd := (hasDerivAt_pair_scalarExp D C ρ y k).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => (hcurve y k t).symm)
    exact hk (by rw [map_sub, map_smul, smul_eq_mul, hd.unique (hc.mul_const (k y)), sub_self])
  refine ⟨c, hc, ?_⟩
  apply LinearMap.ext
  intro k
  apply LinearMap.ext
  intro y
  change -((D.coefficientLie ρ Z).dualMap k y) = ((-c) • k) y
  rw [LinearMap.dualMap_apply, hLie]
  simp only [LinearMap.smul_apply, Module.End.one_apply, map_smul, neg_smul]
  rfl

private theorem lie_expCharacter_inv (P : RealRepresentation.{u,v,w,h} D C)
    (hP : HasCentralCharacter σ P.linearAction χ⁻¹) {c : ℂ}
    (hc : HasDerivAt (expCharacter D χ) c 0) : P.lie Z = (-c) • 1 := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change (P.lie Z x : P.Space) = (-c) • (x : P.Space)
  have hd := P.differentiates (scalarDirection D) x
  simp only [complexify_scalarDirection D C, pointsExp_scalarDirection D C] at hd
  have he (t : ℝ) : P.action (scalarPoint σ (positiveRealScalarExp t).val) (x : P.Space) =
      (expCharacter D χ t)⁻¹ • (x : P.Space) := by
    change P.linearAction (scalarCentral σ (positiveRealScalarExp t).val) (x : P.Space) =
      (expCharacter D χ t)⁻¹ • (x : P.Space)
    simpa only [expCharacter, MonoidHom.inv_apply, Units.val_inv_eq_inv_val] using
      hP (scalarCentral σ (positiveRealScalarExp t).val) (x : P.Space)
  have hp := (hc.smul hd).congr_of_eventuallyEq (f₁ := fun _ => (x : P.Space))
    (Filter.Eventually.of_forall fun t => by
      change (x : P.Space) = expCharacter D χ t •
        P.action (scalarPoint σ (positiveRealScalarExp t).val) (x : P.Space)
      have hne : expCharacter D χ t ≠ 0 := Units.ne_zero _
      rw [he, smul_smul, mul_inv_cancel₀ hne, one_smul])
  have hzero := hp.unique (hasDerivAt_const (0 : ℝ) (x : P.Space))
  rw [expCharacter_zero, one_smul, he 0, expCharacter_zero, inv_one, one_smul] at hzero
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left hzero

/-- Inverse central characters give the same split generator action on the
Hilbert representation and the dual coefficient module. -/
def HarrisSplitInfinitesimalCharacterStatement
    (ρ₀ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)
    (χ₀ : Subgroup.center (D.rationalInvolution.Points ℝ) →* ℂˣ)
    (P : RealRepresentation.{u,v,w,h} D C) : Prop :=
  IsIrreducibleCoefficient D ρ₀ →
  HasCentralCharacter σ (D.coefficientRepresentation ρ₀) χ₀ →
  HasCentralCharacter σ P.linearAction χ₀⁻¹ →
    ∃ s : ℂ, coefficientDualLie D ρ₀ Z = s • 1 ∧ P.lie Z = s • 1

theorem harrisSplitInfinitesimalCharacter (P : RealRepresentation.{u,v,w,h} D C) :
    HarrisSplitInfinitesimalCharacterStatement D C ρ χ P := by
  intro hirr hχ hP
  obtain ⟨c, hc, hdual⟩ := coefficientDualLie_expCharacter D C ρ χ hirr hχ
  exact ⟨-c, hdual, lie_expCharacter_inv D C χ P hP hc⟩

theorem hasDualInfinitesimalCharacter_iff_normOne_of_centralCharacter
    (P : RealRepresentation.{u,v,w,h} D C)
    (hirr : IsIrreducibleCoefficient D ρ)
    (hχ : HasCentralCharacter σ (D.coefficientRepresentation ρ) χ)
    (hP : HasCentralCharacter σ P.linearAction χ⁻¹) :
    HasDualInfinitesimalCharacter D C ρ P ↔
      HasCommonInfinitesimalCharacter ((coefficientDualLie D ρ).comp (normOneLieInclusion D C))
        (P.lie.comp (normOneLieInclusion D C)) := by
  rw [hasDualInfinitesimalCharacter_iff_normOne,
    and_iff_right (harrisSplitInfinitesimalCharacter D C ρ χ P hirr hχ hP)]

end Langlands.Shimura.KottwitzReal
