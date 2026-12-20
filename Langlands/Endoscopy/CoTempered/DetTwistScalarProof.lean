import Langlands.Endoscopy.CoTempered.DetTwistScalar
import Langlands.Representation.Unitary.CentralCharacterProof
import Langlands.BaseChange.TwistedLocalDescent.DiscriminantWeight

/-! # Evaluation of the central character of a twisted GL block -/

open scoped NNReal TensorProduct
open Langlands.BaseChange.TwistedLocalDescent

namespace Langlands.Endoscopy.CoTempered

universe f u g r

/-- The exponent on the scalar line over the base field includes the degree of the extension. -/
theorem detTwistScalar : DetTwistScalarStatement.{f,u,g,r} := by
  intro F _ _ _ _ E _ tE _ _ _ G _ _ P L T hT ρ ρ₀ τ s hi hsc hu htw σ t m hm
  subst tE
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  obtain ⟨χ⟩ := unitarizableCentralCharacter ρ₀.representation hsc.1 hi hu
  let a := Units.map (algebraMap F E : F →* E) t
  let c : Subgroup.center (GeneralLinear L.k E) := GeneralLinear.scalarToCenter a
  let d := (((T.determinantNorm L.k (GeneralLinear.scalar a) : ℝ≥0) : ℝ) ^ s : ℝ)
  let z := (d : ℂ) * (χ.character c : ℂ)
  refine ⟨z, ?_, ?_⟩
  · obtain ⟨e, he⟩ := htw
    have hρ (v : ρ) : ρ.representation (GeneralLinear.scalar a) v = z • v := by
      obtain ⟨v, rfl⟩ := e.surjective v
      rw [he]
      change (d : ℂ) • e (ρ₀.representation c v) = z • e v
      rw [χ.acts, map_smul, smul_smul]
    intro w
    induction w using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, hx, hy, smul_add]
    | tmul v w =>
      change TensorProduct.map (ρ.representation (L.equiv m).1)
        (τ.representation (L.equiv m).2) _ = _
      rw [hm, TensorProduct.map_tmul]
      change ρ.representation (GeneralLinear.scalar a) v ⊗ₜ[ℂ] τ.representation 1 w = _
      rw [hρ, map_one, Module.End.one_apply, TensorProduct.smul_tmul']
  · have hd : 0 ≤ d := Real.rpow_nonneg (NNReal.coe_nonneg _) _
    have ha : T.normalizedAbs a = LocalField.residueNormalizedAbsoluteValue F t ^
        Module.finrank F E := by
      change (LocalFieldData.ofInstances E).normalizedAbs (algebraMap F E (t : F)) = _
      rw [normalizedAbs_ofInstances, ← residueNormalizedAbsoluteValue_norm (F := F),
        Algebra.norm_algebraMap, map_pow]
    unfold z
    rw [norm_mul, χ.norm_eq_one, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hd]
    unfold d
    rw [T.determinantNorm_scalar, Units.val_pow_eq_pow_val, NNReal.coe_pow,
      T.normalizedAbsUnits_coe, ha, ← pow_mul, ← Real.rpow_natCast_mul
        ((LocalField.residueNormalizedAbsoluteValue F).nonneg _), Nat.cast_mul]

end Langlands.Endoscopy.CoTempered
