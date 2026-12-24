import Langlands.Endoscopy.GenericIntertwining.PadicArtinWeights
import Langlands.Endoscopy.GenericIntertwining.ContragredientProductProof
import Langlands.Endoscopy.Classical.ReflectionPureArtin

/-! # Inverse lifts and the transposed Artin action -/

namespace Langlands.Endoscopy.GenericIntertwining

open _root_.Langlands.LocalFactor LocalFactor.CommonClosure Correspondence Parameter Matrix
open ClassicalReflection (factorCoords factorCoords_weil)

universe u v t

/-- Compare the diagonal of a general linear parameter at the inverse lift
with the diagonal of its Artin factor at the given lift. -/
theorem padicArtinWeights : PadicArtinWeightsStatement.{u,v,t} := by
  intro p hp F e
  constructor
  · intro w hw
    change reciprocityHom F (baseReciprocityCandidate F e) (w.val)⁻¹ = -1
    rw [map_inv]
    change (RankOne.reciprocityUnits F (baseReciprocityCandidate F e) w.val)⁻¹ = -1
    rw [← IsBaseReciprocity.units_eq F (baseReciprocityCandidate_spec F e) w, hw]
    apply Units.ext
    simp [baseFieldUnitsEquiv_apply]
    change (IntermediateField.botEquiv F.Carrier (AlgebraicClosure F.Carrier)
      (-1 : (⊥ : IntermediateField F.Carrier (AlgebraicClosure F.Carrier))))⁻¹ = -1
    rw [map_neg, map_one, inv_neg, inv_one]
  intro E w hw
  have hd : (geometricNorm F E).diagonal w⁻¹ = 1 := by
    have h := spectral_at_neg_one F e E w hw 1
    rw [CommonClosureSpectral.character_one] at h
    have hn : (geometricNorm F E).norm w = 1 := by
      apply Complex.ofReal_injective
      rw [← geometricNorm_spec, Complex.ofReal_one]
      exact congrArg Units.val h
    rw [map_inv, inv_eq_one]
    have hh : (geometricNorm F E).half w = 1 := by
      change Real.sqrt ((geometricNorm F E).norm w) = 1
      rw [hn, Real.sqrt_one]
    apply Subtype.ext
    change (SpecialLinearGroup.diag2 ((geometricNorm F E).half w : ℂ)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ((geometricNorm F E).positive w)).ne')).val = 1
    simp [SpecialLinearGroup.diag2n_coe, hh]
  refine ⟨hd, ?_⟩
  intro n φ T hT τ s f C U hφ hU ht
  have hn : n = s.card := by simpa using Fintype.card_congr f
  subst n
  let eC := (GeneralLinearGroup.toLin C).toLinearEquiv
  let J := factorCoords.{u,v} φ eC
  let b := Pi.basisFun ℂ (Fin s.card)
  let B := b.dualBasis.map J.symm
  let A := (artinFactorPair.{u,v} F E φ).representation w
  have entry (i j : Fin s.card) : B.repr (A (B j)) i = U.val j i := by
    have hY : eC (U.val *ᵥ b i) =
        (φ.val (w⁻¹, (geometricNorm F E).diagonal w⁻¹)).val *ᵥ eC (b i) := by
      rw [hd, hφ]
      change C.val *ᵥ (U.val *ᵥ b i) = (C * U * C⁻¹).val *ᵥ (C.val *ᵥ b i)
      rw [mulVec_mulVec, mulVec_mulVec, ← Units.val_mul, ← Units.val_mul, inv_mul_cancel_right]
    rw [show B = b.dualBasis.map J.symm from rfl, Module.Basis.map_repr,
      LinearEquiv.trans_apply, LinearEquiv.symm_symm, Module.Basis.dualBasis_repr]
    rw [factorCoords_weil φ eC w _ _ _ hY, Module.Basis.map_apply,
      LinearEquiv.apply_symm_apply, Module.Basis.dualBasis_apply]
    simp [b]
  refine ⟨Fin.revPerm.trans f, B.reindex Fin.revPerm.symm, ?_, ?_⟩
  · intro i j hji
    rw [LinearMap.toMatrix_apply, Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply,
      Equiv.symm_symm, entry]
    exact hU (Fin.rev_lt_rev.mpr hji)
  · intro i
    rw [LinearMap.toMatrix_apply, Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply,
      Equiv.symm_symm, entry]
    exact ht _

end Langlands.Endoscopy.GenericIntertwining
