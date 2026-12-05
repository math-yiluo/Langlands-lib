import Mathlib.LinearAlgebra.RootSystem.Hom

/-! # Equivalences of flipped root pairings -/

noncomputable section

namespace Langlands.Covering.Dual

variable {ι₁ ι₂ R M₁ N₁ M₂ N₂ : Type*} [CommRing R]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup N₁] [Module R N₁]
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup N₂] [Module R N₂]
  {P₁ : RootPairing ι₁ R M₁ N₁} {P₂ : RootPairing ι₂ R M₂ N₂}

/-- An equivalence of root pairings `P₁ ≃ P₂` gives an equivalence of the flipped pairings
`P₁.flip ≃ P₂.flip`, with the same map of indices: its weight map is the inverse of the
coweight equivalence `N₂ ≃ N₁`, and its contravariant coweight map is the inverse of the weight
equivalence `M₁ ≃ M₂`. -/
def rootPairingEquivFlip (f : RootPairing.Equiv P₁ P₂) : RootPairing.Equiv P₁.flip P₂.flip where
  weightMap := f.coweightEquiv.symm
  coweightMap := f.weightEquiv.symm
  indexEquiv := f.indexEquiv
  weight_coweight_transpose := by
    ext m n
    have h := LinearMap.congr_fun
      (RootPairing.Hom.weight_coweight_transpose_apply P₁ P₂ (f.coweightEquiv.symm n) f.toHom)
      (f.weightEquiv.symm m)
    simpa using h
  root_weightMap := by
    ext i
    have h := RootPairing.Hom.coroot_coweightMap_apply P₁ P₂ (f.indexEquiv i) f.toHom
    simp only [Equiv.symm_apply_apply] at h
    simp [← h]
  coroot_coweightMap := by
    ext i
    have h := RootPairing.Hom.root_weightMap_apply P₁ P₂ (f.indexEquiv.symm i) f.toHom
    simp only [Equiv.apply_symm_apply] at h
    simp [← h]
  bijective_weightMap := f.coweightEquiv.symm.bijective
  bijective_coweightMap := f.weightEquiv.symm.bijective

@[simp]
theorem rootPairingEquivFlip_indexEquiv (f : RootPairing.Equiv P₁ P₂) (i : ι₁) :
    (rootPairingEquivFlip f).indexEquiv i = f.indexEquiv i :=
  rfl

end Langlands.Covering.Dual
