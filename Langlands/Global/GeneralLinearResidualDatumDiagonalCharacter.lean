import Langlands.Global.GeneralLinearResidualDatumWeylParameter
import Langlands.Global.AdelicStandardRootFunctional
import Langlands.Global.Factors.CuspidalPairLineRegularity

/-! # Diagonal weights of the determinant parameters of a standard parabolic -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField TensorProduct
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear
open Langlands.GeneralLinear (BlockShape)
open GeneralLinearStandardFamily AdelicBlockEisensteinGeometry

variable (F : Type) [Field F] [NumberField F] {n : ℕ} (B : BlockShape n)
local notation "fam" => family F n
local notation "J" => blockIndex F n B
local notation "𝕜" => CommRingCat.of F
local notation "𝔻" => splitTorus.commGroupScheme (Spec 𝕜) (ULift (Fin n))
local notation "mG" => blockLeviHom (Fin n) 𝕜 (blockShapeWeight B)
local notation "G" => groupScheme (Fin n) 𝕜
private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin n) 𝕜
private local instance : Smooth (G).X.hom := smoothStatement (Fin n) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance

/-- The character induced by a standard block determinant on the full diagonal torus. -/
def diagonalBlockCharacter (j : Fin B.length) : characterLattice 𝔻 :=
  rationalCharacters.equivCharacterLattice (fam).T
    (characterRestrict ((fam).torus J ≫ (fam).l J) (blockCharacter F B j))

omit [NumberField F] in
private theorem latticePairing_blockDet_sum {A : CommGroupScheme (Spec 𝕜)}
    (g : A.toGrp ⟶ blockLeviScheme (Fin n) 𝕜 (blockShapeWeight B))
    (e : Fin n → ℤ) (ν : cocharacterLattice A)
    (hν : CommGroupScheme.groupHom ν ≫ g ≫ mG = diagonalCocharacter (Fin n) 𝕜 e)
    (j : Fin B.length) :
    latticePairing A (characterRestrict g (blockDeterminantCharacter 𝕜 B j)) ν =
      ∑ a, e (B.index j a) := by
  rw [latticePairing_apply]
  apply gmEndEquiv_eq_of_points
  intro U x
  apply (Gm.pointsEquiv (Spec 𝕜) U).injective
  rw [map_zpow]
  change characterEval (blockDeterminantCharacter 𝕜 B j) U
    (x ≫ (CommGroupScheme.groupHom ν ≫ g).hom.hom) = _
  apply Units.ext
  rw [characterEval_blockDeterminantCharacter, Category.assoc, ← Grp.comp_hom_hom,
    Category.assoc, hν, pointsEquiv_diagonalCocharacter, coe_diagonalUnits,
    Matrix.submatrix_diagonal _ _ (B.index j).injective, Matrix.det_diagonal]
  simp only [Function.comp_apply]
  generalize (Finset.univ : Finset (Fin (B.size j))) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, Units.val_mul, ih]

omit [NumberField F] in
/-- A cocharacter of arbitrary weights pairs by summing the weights in the block. -/
theorem latticePairing_diagonalBlockCharacter (j : Fin B.length) (e : Fin n → ℤ) :
    latticePairing 𝔻 (diagonalBlockCharacter F B j) (cocharacterOfWeights F e) =
      ∑ a, e (B.index j a) := by
  let g := (fam).torus J ≫ (leviIso F B).hom
  have hg : CommGroupScheme.groupHom (cocharacterOfWeights F e) ≫ g ≫ mG =
      diagonalCocharacter (Fin n) 𝕜 e := by
    rw [← blockLeviInclusion_comp]
    simp only [g, Category.assoc, leviIso_hom_comp, StandardParabolicFamily.torus_comp]
    exact cocharacterOfWeights_comp_diagonalTorus F e
  have hi : g ≫ blockLeviInclusion F B =
      ((fam).torus J ≫ (fam).l J) ≫ (parabolicIso F B).hom := by
    let p := blockParabolicHom (Fin n) 𝕜 (blockShapeWeight B)
    let : Mono p.hom.hom := Over.mono_of_mono_left _
    let : Mono p := (Grp.forget _).mono_of_mono_map (f := p) (by change Mono p.hom.hom; infer_instance)
    apply (cancel_mono p).mp
    simp only [p, g, Category.assoc, parabolicIso_hom_comp, leviIso_hom_comp]
  have h := latticePairing_blockDet_sum F B g e _ hg j
  rw [← characterRestrict_blockLeviInclusion_parabolicBlockCharacter, ← AddMonoidHom.comp_apply,
    ← characterRestrict_comp, hi, characterRestrict_comp, AddMonoidHom.comp_apply] at h
  exact h

omit [NumberField F] in
/-- The block determinant has exponent one on its block and zero elsewhere. -/
theorem characterCoordEquiv_diagonalBlockCharacter (j : Fin B.length) (r : Fin n) :
    characterCoordEquiv (Fin n) F (diagonalBlockCharacter F B j) r =
      if B.coordinateBlock r = j then 1 else 0 := by
  have h := latticePairing_diagonalBlockCharacter F B j (Pi.single r 1)
  rw [latticePairing_coord, cocharacterCoordEquiv_cocharacterOfWeights] at h
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true] at h
  rw [h]
  by_cases he : B.coordinateBlock r = j
  · subst j
    let a : Fin (B.size (B.coordinateBlock r)) := (B.indexEquiv.symm r).2
    have ha : B.index (B.coordinateBlock r) a = r := B.indexEquiv.apply_symm_apply r
    rw [Fintype.sum_eq_single a, ite_eq_left ha, ite_eq_left rfl]
    intro b hb
    exact ite_eq_right (fun h' => hb ((B.index _).injective (h'.trans ha.symm)))
  · rw [ite_eq_right he]
    apply Finset.sum_eq_zero
    intro a _
    apply ite_eq_right
    rintro rfl
    exact he (by simp [BlockShape.coordinateBlock, BlockShape.index])

end Langlands.Global.GeneralLinearResidual
