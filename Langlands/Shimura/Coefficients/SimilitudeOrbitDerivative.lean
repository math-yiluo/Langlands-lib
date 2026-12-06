import Langlands.Shimura.Coefficients.SimilitudeCoordinateJet
import Langlands.Shimura.Unitary.SimilitudeCoefficientModule

/-! # Derivatives of similitude orbits from coordinate jets -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

variable (K : Type) [CommRing K] [Algebra K ℂ]

/-- The identity on dual numbers, from the scalar-action convention of the
coefficient differential to the coordinate ring convention. -/
def dualNumberCoordinateMap : DualRing ℂ →ₐ[K] DualNumber ℂ where
  toRingHom := RingHom.id (DualNumber ℂ)
  commutes' _ := rfl

end Langlands.Shimura.AlgebraInvolution

namespace Langlands.Shimura.AlgebraInvolution.AlgebraicRepresentation

variable {K : Type} {A W : Type*} [CommRing K] [Ring A] [Algebra K A]
  [AddCommGroup W] [Module K W] [Algebra K ℂ]
  {σ : AlgebraInvolution K A}
  {ι : Type} [Fintype ι] (b : Module.Basis ι K A)

private theorem hasDerivAt_pair_specialization
    {g : ℝ → σ.Points ℂ} {q : σ.Points (DualRing ℂ)} {t : ℝ}
    (h : σ.SimilitudeCoordinateJet b g (σ.pointsMap (dualNumberCoordinateMap K) q) t)
    (φ : ℂ ⊗[K] W →ₗ[ℂ] ℂ)
    (y : σ.similitudeCoordinateRing b ⊗[K] W) :
    HasDerivAt (fun s => φ ((σ.similitudeHom b (g s)).toLinearMap.rTensor W y))
      (φ (dualSnd W ((σ.similitudeHom b q).toLinearMap.rTensor W y))) t := by
  induction y using TensorProduct.inductionOn with
  | tmul c w =>
    have hclass : σ.similitudeHom b (σ.pointsMap (dualNumberCoordinateMap K) q) =
        (dualNumberCoordinateMap K).comp (σ.similitudeHom b q) := by
      apply (σ.similitudeHomEquiv (S := DualNumber ℂ) b).injective
      change σ.similitudePoint b _ = σ.similitudePoint b _
      have h₁ : σ.similitudePoint b (σ.similitudeHom b
          (σ.pointsMap (dualNumberCoordinateMap K) q)) = σ.pointsMap (dualNumberCoordinateMap K) q :=
        σ.similitudePoint_similitudeHom b _
      have h₂ : σ.similitudePoint b ((dualNumberCoordinateMap K).comp (σ.similitudeHom b q)) =
          σ.pointsMap (dualNumberCoordinateMap K) (σ.similitudePoint b (σ.similitudeHom b q)) :=
        σ.similitudePoint_comp b (σ.similitudeHom b q) (dualNumberCoordinateMap K)
      exact h₁.trans ((congrArg (fun x : σ.Points (DualRing ℂ) =>
        σ.pointsMap (dualNumberCoordinateMap K) x) (σ.similitudePoint_similitudeHom b q).symm).trans
          h₂.symm)
    have hpair (z : ℂ) : φ (z ⊗ₜ[K] w) = z * φ ((1 : ℂ) ⊗ₜ[K] w) := by
      have hsmul : z • ((1 : ℂ) ⊗ₜ[K] w) = z ⊗ₜ[K] w := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [← hsmul, _root_.map_smul, smul_eq_mul]
    have hder := (SimilitudeCoordinateJet.regularFunction σ b h c).2
    rw [hclass] at hder
    change HasDerivAt (fun s => σ.similitudeHom b (g s) c)
      (DualRing.snd (σ.similitudeHom b q c)) t at hder
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, dualSnd_tmul]
    have hcurve : (fun s => φ (σ.similitudeHom b (g s) c ⊗ₜ[K] w)) =
        fun s => σ.similitudeHom b (g s) c * φ ((1 : ℂ) ⊗ₜ[K] w) :=
      funext fun s => hpair _
    rw [hcurve, hpair (DualRing.snd (σ.similitudeHom b q c))]
    exact hder.mul_const _
  | add y z hy hz =>
    simp only [_root_.map_add]
    exact hy.add hz

/-- Every complex-linear matrix coefficient of an algebraic orbit has the derivative
computed by the dual-number point when the coordinate jet is prescribed. -/
theorem hasDerivAt_pair_act_of_coordinateJet (ρ : σ.AlgebraicRepresentation W)
    {g : ℝ → σ.Points ℂ} {q : σ.Points (DualRing ℂ)} {t : ℝ}
    (h : σ.SimilitudeCoordinateJet b g (σ.pointsMap (dualNumberCoordinateMap K) q) t)
    (φ : ℂ ⊗[K] W →ₗ[ℂ] ℂ)
    (x : ℂ ⊗[K] W) :
    HasDerivAt (fun s => φ (ρ.act ℂ (g s) x))
      (φ (dualSnd W (ρ.act (DualRing ℂ) q (dualIncl W x)))) t := by
  induction x using TensorProduct.inductionOn with
  | tmul z w =>
    have hunit : HasDerivAt (fun s => φ (ρ.act ℂ (g s) ((1 : ℂ) ⊗ₜ[K] w)))
        (φ (dualSnd W (ρ.act (DualRing ℂ) q (dualIncl W ((1 : ℂ) ⊗ₜ[K] w))))) t := by
      simp only [dualIncl_tmul, _root_.map_one, ρ.act_one_tmul b]
      exact hasDerivAt_pair_specialization b h φ
        (ρ.act (σ.similitudeCoordinateRing b) (σ.universalSimilitude b)
          ((1 : σ.similitudeCoordinateRing b) ⊗ₜ[K] w))
    have hsmul : z • ((1 : ℂ) ⊗ₜ[K] w) = z ⊗ₜ[K] w := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    let F (s : ℝ) : ℂ ⊗[K] W →ₗ[ℂ] ℂ := φ.comp (ρ.act ℂ (g s)).toLinearMap
    let D : ℂ ⊗[K] W →ₗ[ℂ] ℂ :=
      (φ.comp (dualSnd W)).comp
        (((ρ.act (DualRing ℂ) q).restrictScalars ℂ).toLinearMap.comp (dualIncl W))
    change HasDerivAt (fun s => F s (z ⊗ₜ[K] w)) (D (z ⊗ₜ[K] w)) t
    rw [← hsmul]
    simp only [_root_.map_smul, smul_eq_mul]
    exact hunit.const_mul z
  | add x y hx hy =>
    simp only [_root_.map_add]
    exact hx.add hy

end Langlands.Shimura.AlgebraInvolution.AlgebraicRepresentation

namespace Langlands.Shimura.CentralSimpleUnitaryData

open NumberField _root_.Algebra AlgebraInvolution

variable {E F A : Type*} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {K : Type} [Field K] [Algebra ℚ K] [Algebra K ℂ]
  {W : Type*} [AddCommGroup W] [Module K W]
  (ρ : (D.rationalInvolution.baseChange K).AlgebraicRepresentation W)

/-- The complex scalar extension of the tangent point that defines the Harris
coefficient Lie action. -/
def coefficientTangentPoint (X : D.complexLieAlgebra) :
    (D.rationalInvolution.baseChange K).Points (DualRing ℂ) :=
  (D.rationalInvolution.baseChange K).tangentPoint
    (D.complexTowerLie K X : ℂ ⊗[K] (K ⊗[ℚ] A))
    (((D.rationalInvolution.baseChange K).baseChange ℂ).lieMultiplier
      (D.injective_algebraMap_complex K) (D.complexTowerLie K X))
    (((D.rationalInvolution.baseChange K).baseChange ℂ).add_apply_eq_lieMultiplier
      (D.injective_algebraMap_complex K) (D.complexTowerLie K X))

omit [IsScalarTower E F A] in
/-- A real curve whose complex coordinates have the jet of the coefficient tangent
point differentiates each matrix coefficient by the canonical coefficient Lie action. -/
theorem hasDerivAt_pair_coefficientRepresentation {ι : Type} [Fintype ι]
    (b : Module.Basis ι K (K ⊗[ℚ] A))
    {g : ℝ → D.rationalInvolution.Points ℝ} {t : ℝ}
    (X : D.complexLieAlgebra)
    (h : (D.rationalInvolution.baseChange K).SimilitudeCoordinateJet b
      (fun s => D.rationalInvolution.towerPoints K ℂ
        (D.rationalInvolution.pointsMap ((Algebra.ofId ℝ ℂ).restrictScalars ℚ) (g s)))
      ((D.rationalInvolution.baseChange K).pointsMap (dualNumberCoordinateMap K)
        (D.coefficientTangentPoint (K := K) X)) t)
    (φ : ℂ ⊗[K] W →ₗ[ℂ] ℂ) (v : ℂ ⊗[K] W) :
    HasDerivAt (fun s => φ (D.coefficientRepresentation ρ (g s) v))
      (φ (D.coefficientLie ρ X v)) t := by
  have hd := ρ.hasDerivAt_pair_act_of_coordinateJet b h φ v
  simpa only [coefficientRepresentation_apply, coefficientTangentPoint,
    act_tangentPoint_coefficientLie, _root_.map_add, dualSnd_dualIncl, dualSnd_dualEps,
    zero_add] using hd

end Langlands.Shimura.CentralSimpleUnitaryData
