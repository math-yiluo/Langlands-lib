import Langlands.Representation.Plancherel.RationalCharacterTensorParameter

/-! # Local heights and spectral parameters for normalized induction -/

noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct
open Langlands.AlgebraicGeometry.PointTopology
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Endoscopy
open Plancherel

universe u
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (M : GroupScheme (Spec (CommRingCat.of F)))

/-- The local real height of §1.3, in natural logarithms. -/
def localHeight : GroupScheme.rationalPoints M →*
    Multiplicative (GroupScheme.rationalCharacters M →+ ℝ) where
  toFun m := Multiplicative.ofAdd
    ((-Real.log (LocalField.residueCardinality F : ℝ)) • (rationalNormLogarithm M m).toAdd)
  map_one' := by simp
  map_mul' m n := by simp [smul_add]

theorem localHeight_apply (m : GroupScheme.rationalPoints M) (χ : GroupScheme.rationalCharacters M) :
    (localHeight M m).toAdd χ = -Real.log (LocalField.residueCardinality F : ℝ) *
      (rationalNormLogarithm M m).toAdd χ := rfl

theorem exp_localHeight (m : GroupScheme.rationalPoints M) (χ : GroupScheme.rationalCharacters M) :
    Real.exp ((localHeight M m).toAdd χ) =
      LocalField.residueNormalizedAbsoluteValue F (GroupScheme.rationalCharacterEval χ m : F) := by
  have hq : (0 : ℝ) < (LocalField.residueCardinality F : ℝ) := by
    exact_mod_cast (lt_trans Nat.zero_lt_one (LocalField.residueCardinality_gt_one F))
  rw [← rationalNormLogarithm_spec, Real.rpow_def_of_pos hq, localHeight_apply, mul_neg, neg_mul]

/-- Complexification evaluated at the height of `m`. In the tensor notation of
`Plancherel.rationalCharacterTensorParameter` the scalar factor is on the left. -/
def spectralPairing (m : GroupScheme.rationalPoints M) :
    ℂ ⊗[ℤ] GroupScheme.rationalCharacters M →ₗ[ℂ] ℂ where
  toFun z := -(rationalCharacterTensorParameter M z
    (Additive.ofMul (rationalValuationImageProjection M m))) *
      (Real.log (LocalField.residueCardinality F : ℝ) : ℂ)
  map_add' x y := by simp [add_mul, add_comm]
  map_smul' c x := by simp [mul_assoc]

theorem spectralPairing_tmul (m : GroupScheme.rationalPoints M) (s : ℂ)
    (χ : GroupScheme.rationalCharacters M) :
    spectralPairing M m (s ⊗ₜ[ℤ] χ) = s * ((localHeight M m).toAdd χ : ℂ) := by
  rw [localHeight_apply, rationalNormLogarithm_eq_intValuation]
  change -(s * ((rationalCharacterValuation M m).toAdd χ : ℂ)) * _ = _
  push_cast
  ring

theorem spectralPairing_mul (m n : GroupScheme.rationalPoints M)
    (z : ℂ ⊗[ℤ] GroupScheme.rationalCharacters M) :
    spectralPairing M (m * n) z = spectralPairing M m z + spectralPairing M n z := by
  induction z using TensorProduct.inductionOn with
  | tmul s χ => simp [spectralPairing_tmul, mul_add]
  | add x y hx hy => rw [map_add, hx, hy, map_add, map_add, add_add_add_comm]

section Restrict
variable {M} {H : GroupScheme (Spec (CommRingCat.of F))} (f : H ⟶ M)

theorem localHeight_restrict (y : GroupScheme.rationalPoints H) (χ : GroupScheme.rationalCharacters M) :
    (localHeight H y).toAdd (GroupScheme.characterRestrict f χ) =
      (localHeight M (GroupScheme.rationalPoints.map f y)).toAdd χ := by
  rw [localHeight_apply, localHeight_apply, rationalNormLogarithm_characterRestrict]

theorem spectralPairing_restrict (y : GroupScheme.rationalPoints H)
    (z : ℂ ⊗[ℤ] GroupScheme.rationalCharacters M) :
    spectralPairing H y (TensorProduct.map (LinearMap.id : ℂ →ₗ[ℤ] ℂ)
      (GroupScheme.characterRestrict f).toIntLinearMap z) =
    spectralPairing M (GroupScheme.rationalPoints.map f y) z := by
  induction z using TensorProduct.inductionOn with
  | tmul s χ =>
    rw [TensorProduct.map_tmul, spectralPairing_tmul, spectralPairing_tmul]
    exact congrArg (fun t : ℝ => s * (t : ℂ)) (localHeight_restrict f y χ)
  | add x z hx hz => rw [map_add, map_add, map_add, hx, hz]

end Restrict

section CanonicalTopology
variable [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
local instance pointTopology : TopologicalSpace (GroupScheme.rationalPoints M) :=
  rationalPointTopology F M.X

theorem exp_spectralPairing (m : GroupScheme.rationalPoints M)
    (z : ℂ ⊗[ℤ] GroupScheme.rationalCharacters M) :
    Complex.exp (spectralPairing M m z) =
      ((rationalCanonicalCharacterTensorExponential M (Multiplicative.ofAdd z)).val m : ℂ) := rfl

end CanonicalTopology
end Langlands.Endoscopy
