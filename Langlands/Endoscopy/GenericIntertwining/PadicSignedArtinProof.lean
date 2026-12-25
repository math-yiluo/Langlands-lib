import Langlands.Endoscopy.GenericIntertwining.PadicSignedArtin
import Langlands.Endoscopy.GenericIntertwining.PadicArtinWeightsProof

/-! # Labelled diagonals in reversed dual coordinates -/

namespace Langlands.Endoscopy.GenericIntertwining

open _root_.Langlands.LocalFactor LocalFactor.CommonClosure Correspondence Parameter Matrix
open ClassicalReflection (factorCoords factorCoords_weil)
open ArtinBlocks

universe u v

/-- The inverse lift gives the original labelled entries on the Artin pair. -/
theorem padicSignedArtin : PadicSignedArtinStatement.{u,v} := by
  intro p hp F e E w hw n φ P heq T s d h
  obtain ⟨eP⟩ := heq
  obtain ⟨f,C,U,hφ,hU,ht⟩ := h
  have hd := ((padicArtinWeights.{u,v,0} F e).2 E w hw).1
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
  have hQ : DiagonalOn A s d := by
    refine ⟨Fin.revPerm.trans f, B.reindex Fin.revPerm.symm, ?_, ?_⟩
    · intro i j hji
      rw [LinearMap.toMatrix_apply, Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply,
        Equiv.symm_symm, entry]
      exact hU (Fin.rev_lt_rev.mpr hji)
    · intro i
      rw [LinearMap.toMatrix_apply, Module.Basis.reindex_apply, Module.Basis.repr_reindex_apply,
        Equiv.symm_symm, entry]
      exact ht _
  obtain ⟨g,b',hb,hd'⟩ := hQ
  let j := eP.representationEquiv.toLinearEquiv
  have he (v : P) : j (P.representation w v) = A (j v) :=
    LinearMap.congr_fun (eP.representationEquiv.isIntertwining' w) v
  have hmat : LinearMap.toMatrix (b'.map j.symm) (b'.map j.symm) (P.representation w) =
      LinearMap.toMatrix b' b' A := by
    ext i k
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, Module.Basis.map_apply,
      Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm, he,
      LinearEquiv.apply_symm_apply]
  exact ⟨g, b'.map j.symm, hmat.symm ▸ hb, fun i => by rw [hmat, hd']⟩

end Langlands.Endoscopy.GenericIntertwining
