import Langlands.Shimura.Coefficients.SimilitudeOrbitDerivative
import Langlands.Shimura.Unitary.SimilitudeHarishChandraPair

/-! # The coordinate jet of a real similitude exponential -/

noncomputable section

open NumberField Algebra
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

namespace Langlands.Shimura.CentralSimpleUnitaryData

open AlgebraInvolution

variable {E F A : Type*} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F] [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {K : Type} [Field K] [Algebra ℚ K] [Algebra K ℂ]

local notation "R" => (ℝ ⊗[ℚ] A)
local notation "S" => (ℂ ⊗[K] (K ⊗[ℚ] A))
local notation "σ" => D.rationalInvolution
local notation "e" => ((Algebra.ofId ℝ ℂ).restrictScalars ℚ)

private def realToCoefficient : R →ₗ[ℝ] S where
  toFun x := towerMap K ℂ (changeCoefficients e x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' t x := by
    rw [changeCoefficients_ofReal_smul, AlgHom.map_smul_of_tower, RingHom.id_apply]

private theorem hasDerivAt_ofReal_exp_linear (a : ℝ) :
    HasDerivAt (fun t : ℝ => (Real.exp (t * a) : ℂ)) (a : ℂ) 0 := by
  have hd : HasDerivAt (fun t : ℝ => Real.exp (t * a)) a 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).exp
  have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
  change HasDerivAt (fun t : ℝ => (Real.exp (t * a) : ℂ)) (a : ℂ) 0 at h
  exact h

private theorem hasDerivAt_realExp_complex (X : R) (ℓ : R →ₗ[ℝ] ℂ) :
    HasDerivAt (fun t : ℝ => ℓ (D.realExp C (t • X))) (ℓ X) 0 := by
  have hRe := D.hasDerivAt_realExp_smul C X (Complex.reLm.comp ℓ)
  have hIm := D.hasDerivAt_realExp_smul C X (Complex.imLm.comp ℓ)
  have h₁ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hRe
  have h₂ := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 hIm
  convert h₁.add (h₂.mul_const Complex.I) using 1
  · funext t
    exact (Complex.re_add_im (ℓ (D.realExp C (t • X)))).symm
  · exact (Complex.re_add_im (ℓ X)).symm

variable {ι : Type} [Fintype ι] (b : Module.Basis ι K (K ⊗[ℚ] A))

private def coefficientCoordinate (i : ι) : R →ₗ[ℝ] ℂ :=
  (((Algebra.TensorProduct.basis ℂ b).coord i).restrictScalars ℝ).comp
    (realToCoefficient (K := K) (A := A))

omit [IsScalarTower E F A] in
private theorem coefficientTangent_underlying (X : D.realLieAlgebra) :
    (D.complexTowerLie K ((1 : ℂ) ⊗ₜ[ℝ] X) : S) =
      realToCoefficient (K := K) (X : R) := by
  rw [complexTowerLie, LieHom.comp_apply, towerLie_coe, complexLieHom_coe,
    complexLieLinear_tmul, one_smul]
  rfl

omit [IsScalarTower E F A] in
private theorem coefficientTangent_multiplier (X : D.realLieAlgebra) :
    (((σ).baseChange K).baseChange ℂ).lieMultiplier (D.injective_algebraMap_complex K)
      (D.complexTowerLie K ((1 : ℂ) ⊗ₜ[ℝ] X)) = (lieScalar X.2 : ℝ) := by
  apply lieMultiplier_eq
  rw [coefficientTangent_underlying D]
  change towerMap K ℂ (changeCoefficients e (X : R)) +
      (((σ).baseChange K).baseChange ℂ) (towerMap K ℂ (changeCoefficients e (X : R))) =
    algebraMap ℂ S (e (lieScalar X.2))
  rw [← towerMap_involution, ← map_add, ← changeCoefficients_involution, ← map_add,
    add_apply_eq_lieScalar X.2, changeCoefficients_scalar, towerMap_scalar]

omit [IsScalarTower E F A] in
private theorem expMultiplier_coordinate (X : D.realLieAlgebra) (t : ℝ) :
    (lieScalar (t • X).2 : ℝ) = t * lieScalar X.2 :=
  map_smul (((σ).baseChange ℝ).lieMultiplier D.injective_algebraMap_real) t X

private theorem inl_coordinate_eps (x : S) (i : ι) :
    coordinate b ((DualRing.eps : DualRing ℂ) • dualInclusion x) i =
      (coordinate b x i) • (DualRing.eps : DualRing ℂ) := by
  change (Algebra.TensorProduct.basis (DualRing ℂ) b).coord i
    ((DualRing.eps : DualRing ℂ) • dualInclusion x) = _
  rw [map_smul]
  change DualRing.eps * coordinate b (dualInclusion x) i = _
  rw [coordinate_changeCoefficients]
  exact DualRing.eps_mul_algebraMap _

private theorem coordinate_dual_one (i : ι) :
    coordinate b (1 : DualRing ℂ ⊗[K] (K ⊗[ℚ] A)) i =
      algebraMap ℂ (DualRing ℂ) (coordinate b (1 : S) i) := by
  have h := coordinate_changeCoefficients b (DualRing.inl : ℂ →ₐ[K] DualRing ℂ) (1 : S) i
  rw [_root_.map_one] at h
  exact h

omit [IsScalarTower E F A] in
private theorem coordinate_tangent_unit (x : S) (c : ℂ)
    (hx : x + (((σ).baseChange K).baseChange ℂ) x = algebraMap ℂ S c) (i : ι) :
    (((σ).baseChange K).similitudeValues b
      (((σ).baseChange K).tangentPoint x c hx) (SimilitudeVariable.unit i)) =
    DualRing.mk (coordinate b (1 : S) i) (coordinate b x i) := by
  change (Algebra.TensorProduct.basis (DualRing ℂ) b).coord i
    (1 + (DualRing.eps : DualRing ℂ) • dualInclusion x) = _
  rw [map_add]
  change coordinate b (1 : DualRing ℂ ⊗[K] (K ⊗[ℚ] A)) i +
    coordinate b ((DualRing.eps : DualRing ℂ) • dualInclusion x) i = _
  rw [inl_coordinate_eps b, coordinate_dual_one b, DualRing.mk]

omit [IsScalarTower E F A] in
private theorem coordinate_tangent_unitInv (x : S) (c : ℂ)
    (hx : x + (((σ).baseChange K).baseChange ℂ) x = algebraMap ℂ S c) (i : ι) :
    (((σ).baseChange K).similitudeValues b
      (((σ).baseChange K).tangentPoint x c hx) (SimilitudeVariable.unitInv i)) =
    DualRing.mk (coordinate b (1 : S) i) (-coordinate b x i) := by
  change (Algebra.TensorProduct.basis (DualRing ℂ) b).coord i
    (1 - (DualRing.eps : DualRing ℂ) • dualInclusion x) = _
  rw [map_sub]
  change coordinate b (1 : DualRing ℂ ⊗[K] (K ⊗[ℚ] A)) i -
    coordinate b ((DualRing.eps : DualRing ℂ) • dualInclusion x) i = _
  rw [inl_coordinate_eps b, coordinate_dual_one b]
  simp only [DualRing.mk, sub_eq_add_neg, neg_smul]

omit [IsScalarTower E F A] [Algebra K ℂ] in
private theorem similitudeValues_pointsMap {T T' : Type} [CommRing T] [CommRing T']
    [Algebra K T] [Algebra K T'] (a : T →ₐ[K] T') (g : ((σ).baseChange K).Points T)
    (i : SimilitudeVariable ι) :
    ((σ).baseChange K).similitudeValues b (((σ).baseChange K).pointsMap a g) i =
      a (((σ).baseChange K).similitudeValues b g i) := by
  cases i with
  | unit i => exact coordinate_changeCoefficients b a _ i
  | unitInv i => exact coordinate_changeCoefficients b a _ i
  | multiplier => rfl
  | multiplierInv => rfl

omit [IsScalarTower E F A] in
/-- The value at the identity and the derivatives of the algebra coordinates, their inverse,
and the multiplier determine the coordinate jet of a real curve. -/
theorem coefficientCoordinateJet_of_hasDerivAt (X : D.realLieAlgebra)
    {g : ℝ → (σ).Points ℝ} (h₀ : g 0 = 1)
    (hcurve : ∀ ℓ : R →ₗ[ℝ] ℂ, HasDerivAt (fun t => ℓ (g t).realElement) (ℓ X) 0)
    (hinv : ∀ ℓ : R →ₗ[ℝ] ℂ, HasDerivAt (fun t => ℓ ((g t)⁻¹).realElement) (-ℓ X) 0)
    (hν : HasDerivAt (fun t => ((Points.multiplier σ ℝ (g t) : ℝ) : ℂ))
      (lieScalar X.2 : ℝ) 0) :
    ((σ).baseChange K).SimilitudeCoordinateJet b
      (fun t : ℝ => (σ).towerPoints K ℂ ((σ).pointsMap e (g t)))
      (((σ).baseChange K).pointsMap (dualNumberCoordinateMap K)
        (D.coefficientTangentPoint (K := K) ((1 : ℂ) ⊗ₜ[ℝ] X))) 0 := by
  let Y : S := D.complexTowerLie K ((1 : ℂ) ⊗ₜ[ℝ] X)
  let c : ℂ := (((σ).baseChange K).baseChange ℂ).lieMultiplier
    (D.injective_algebraMap_complex K) (D.complexTowerLie K ((1 : ℂ) ⊗ₜ[ℝ] X))
  have hc : c = (lieScalar X.2 : ℝ) := coefficientTangent_multiplier D X
  have hY : Y = realToCoefficient (K := K) (X : R) := coefficientTangent_underlying D X
  have hval (i : ι) : coordinate b (1 : S) i = coefficientCoordinate b i (1 : R) := by
    change coordinate b (1 : S) i = coordinate b
      (towerMap K ℂ (changeCoefficients e (1 : R))) i
    rw [_root_.map_one, _root_.map_one]
  intro i
  rw [similitudeValues_pointsMap D b, coefficientTangentPoint]
  cases i with
  | unit i =>
      rw [coordinate_tangent_unit D b]
      change DualRing.fst (DualRing.mk (coordinate b (1 : S) i) (coordinate b Y i)) =
        coefficientCoordinate b i (g 0).realElement ∧
        HasDerivAt (fun t : ℝ => coefficientCoordinate b i (g t).realElement)
          (DualRing.snd (DualRing.mk (coordinate b (1 : S) i) (coordinate b Y i))) 0
      rw [DualRing.fst_mk, DualRing.snd_mk, hY]
      exact ⟨by rw [h₀]; exact hval i, hcurve (coefficientCoordinate b i)⟩
  | unitInv i =>
      rw [coordinate_tangent_unitInv D b]
      change DualRing.fst (DualRing.mk (coordinate b (1 : S) i) (-coordinate b Y i)) =
        coefficientCoordinate b i ((g 0)⁻¹).realElement ∧
        HasDerivAt (fun t : ℝ => coefficientCoordinate b i ((g t)⁻¹).realElement)
          (DualRing.snd (DualRing.mk (coordinate b (1 : S) i) (-coordinate b Y i))) 0
      rw [DualRing.fst_mk, DualRing.snd_mk, hY]
      exact ⟨by rw [h₀, inv_one]; exact hval i, hinv (coefficientCoordinate b i)⟩
  | multiplier =>
      change DualRing.fst ((1 : DualRing ℂ) + c • DualRing.eps) =
        ((Points.multiplier σ ℝ (g 0) : ℝ) : ℂ) ∧
        HasDerivAt (fun t : ℝ => ((Points.multiplier σ ℝ (g t) : ℝ) : ℂ))
          (DualRing.snd ((1 : DualRing ℂ) + c • DualRing.eps)) 0
      simp only [DualRing.fst_add, DualRing.fst_one, DualRing.fst_smul, DualRing.fst_eps,
        DualRing.snd_add, DualRing.snd_one, DualRing.snd_smul, DualRing.snd_eps,
        mul_zero, mul_one, add_zero, zero_add, hc]
      exact ⟨by simp [h₀], hν⟩
  | multiplierInv =>
      let ν (t : ℝ) : ℂ := ((Points.multiplier σ ℝ (g t) : ℝ) : ℂ)
      have hν₀ : ν 0 = 1 := by simp [ν, h₀]
      change DualRing.fst ((1 : DualRing ℂ) - c • DualRing.eps) =
        ((((Points.multiplier σ ℝ (g 0))⁻¹ : ℝˣ) : ℝ) : ℂ) ∧
        HasDerivAt (fun t : ℝ => ((((Points.multiplier σ ℝ (g t))⁻¹ : ℝˣ) : ℝ) : ℂ))
          (DualRing.snd ((1 : DualRing ℂ) - c • DualRing.eps)) 0
      have hd := hν.inv (show ν 0 ≠ 0 by rw [hν₀]; exact one_ne_zero)
      simp only [DualRing.fst_sub, DualRing.fst_one, DualRing.fst_smul, DualRing.fst_eps,
        DualRing.snd_sub, DualRing.snd_one, DualRing.snd_smul, DualRing.snd_eps,
        mul_zero, mul_one, sub_zero, zero_sub, hc, Units.val_inv_eq_inv_val, Complex.ofReal_inv]
      change 1 = (ν 0)⁻¹ ∧ HasDerivAt (fun t : ℝ => (ν t)⁻¹) (-(lieScalar X.2 : ℝ) : ℂ) 0
      refine ⟨by rw [hν₀, inv_one], ?_⟩
      change HasDerivAt (fun t : ℝ => (ν t)⁻¹) (-(lieScalar X.2 : ℝ) / ν 0 ^ 2) 0 at hd
      simpa only [hν₀, one_pow, div_one] using hd

/-- In algebra coordinates, the real exponential has jet \(1+\varepsilon X\)
after passage to the complex coefficient group. -/
theorem coefficientCoordinateJet_pointsExp (X : D.realLieAlgebra) :
    ((σ).baseChange K).SimilitudeCoordinateJet b
      (fun t : ℝ => (σ).towerPoints K ℂ ((σ).pointsMap e (D.pointsExp C (t • X))))
      (((σ).baseChange K).pointsMap (dualNumberCoordinateMap K)
        (D.coefficientTangentPoint (K := K) ((1 : ℂ) ⊗ₜ[ℝ] X))) 0 := by
  apply D.coefficientCoordinateJet_of_hasDerivAt b X
  · rw [zero_smul, pointsExp_zero]
  · intro ℓ
    exact D.hasDerivAt_realExp_complex C (X : R) ℓ
  · intro ℓ
    have hd := D.hasDerivAt_realExp_complex C (-(X : R)) ℓ
    rw [map_neg] at hd
    change HasDerivAt (fun t : ℝ => ℓ (D.realExp C (-(t • (X : R))))) _ 0
    simpa only [← smul_neg] using hd
  · change HasDerivAt (fun t : ℝ => (Real.exp (lieScalar (t • X).2) : ℂ)) _ 0
    simpa only [expMultiplier_coordinate] using
      hasDerivAt_ofReal_exp_linear (lieScalar X.2 : ℝ)

variable [Module.Finite ℚ A] {W : Type*} [AddCommGroup W] [Module K W]

/-- The derivative of a matrix coefficient along the real exponential is the action of
the complexified Lie generator on the algebraic coefficients. -/
theorem hasDerivAt_pair_coefficientRepresentation_pointsExp
    (ρ : ((σ).baseChange K).AlgebraicRepresentation W) (X : D.realLieAlgebra)
    (φ : ℂ ⊗[K] W →ₗ[ℂ] ℂ) (v : ℂ ⊗[K] W) :
    HasDerivAt (fun t : ℝ => φ (D.coefficientRepresentation ρ (D.pointsExp C (t • X)) v))
      (φ (D.coefficientLie ρ ((1 : ℂ) ⊗ₜ[ℝ] X) v)) 0 :=
  D.hasDerivAt_pair_coefficientRepresentation ρ (Module.finBasis K (K ⊗[ℚ] A)) _
    (D.coefficientCoordinateJet_pointsExp C _ X) φ v

end Langlands.Shimura.CentralSimpleUnitaryData
