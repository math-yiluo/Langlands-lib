import Langlands.Ngo.PrincipalConstructionProof
import Langlands.Ngo.KostantCoordinatesProof
import Langlands.GroupScheme.Lie.VectorActionProof
import Langlands.AlgebraicGeometry.AffinePointGluing

/-! # The square action and the Kostant section -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme
open Langlands.GroupScheme.GmCoordinateAction
open scoped CategoryTheory.MonObj
universe u

namespace Langlands.Ngo

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

/-- The sum of positive coroots viewed as a cocharacter of the pinned group. -/
def principalGm : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G :=
  CommGroupScheme.groupHom (principalCocharacter p) ≫ p.inclusion

theorem principalGrade_le_principalGm (n : ℤ) :
    principalGrade p n ≤ weightSpace (principalGm p) (Gm.powerHom _ (2 * n)) := by
  let : Smooth G.X.hom := p.isConnectedReductive.smooth
  rw [principalGm, weightSpace_cocharacter_eq_iSup p.isSplitTorus]
  by_cases hn : n = 0
  · rw [hn, principalGrade_zero_eq_weightSpace]
    exact le_iSup_of_le 0 (le_iSup_of_le (by simp) le_rfl)
  rw [principalGrade, ite_eq_right hn]
  refine iSup₂_le fun a ha => ?_
  have he : latticePairing p.torus (p.rootDatum.root a) (principalCocharacter p) = 2 * n := by
    rw [pairing_principalCocharacter, ha]
  exact le_iSup₂ (f := fun χ (_ : latticePairing p.torus χ (principalCocharacter p) =
    2 * n) => weightSpace p.inclusion χ) _ he

namespace KostantSquare

variable {p} {A : Type u} [CommRing A] [Algebra k A]

theorem grade {n : ℤ} {x : Additive (lieKernel G k)} (hx : x ∈ principalGrade p n) (t : Aˣ) :
    adjoint G A (unitPoint (C := CommAlgCat.of (CommRingCat.of k) A) t ≫
      (principalGm p).hom.hom) (lieKernelMapLinear G (Algebra.ofId k A) x) =
        ((t ^ 2) ^ n : Aˣ).val • lieKernelMapLinear G (Algebra.ofId k A) x := by
  have h := principalGrade_le_principalGm p n hx
  rw [mem_weightSpace.mp h, Lie.characterValue, Gm.powerHom_apply, Gm.comp_zsmul_id,
    map_zpow, unitPoint]
  erw [MulEquiv.apply_symm_apply, zpow_mul, zpow_ofNat]

/-- Dilation by the square followed by the principal adjoint action fixes
   the translation vector and acts with the doubled coordinate weights. -/
theorem vector (t : Aˣ) (v : KostantTuple p A) :
    adjoint G A (unitPoint (C := CommAlgCat.of (CommRingCat.of k) A) t ≫
      (principalGm p).hom.hom) ((t ^ 2 : Aˣ).val • kostantVector p v) =
      kostantVector p (kostantScale p (t ^ 2) v) := by
  have hm : principalMinus p ∈ principalGrade p (-1) := by
    unfold principalMinus
    split
    · next h => exact h.choose_spec.1
    · exact Submodule.zero_mem _
  rw [map_smul, kostantVector, map_add, grade hm t, zpow_neg_one, smul_add,
    smul_smul, Units.mul_inv, one_smul, kostantVector, map_sum, Finset.smul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hj : (kostantBasis p j i).val ∈ principalGrade p j.down.val :=
    (kostantBasis p j i).property.1
  rw [map_smul, grade hj t, zpow_natCast, smul_smul, smul_smul, kostantScale, kostantWeight]
  simp only [Units.val_pow_eq_pow_val]
  rw [pow_succ _ j.down.val]
  congr 1
  ac_rfl

variable {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}

theorem affine (hg : GoodCharacteristic k p.base) (hχ : IsCharacteristicMap p χ)
    (hε : IsKostantSection p χ ε) (δ : ToralDilation k p.rootDatum)
    (t : Aˣ) (x : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A)) ⟶
      toralBase k p.rootDatum) :
    δ.baseAction.act (unitPoint (C := CommAlgCat.of (CommRingCat.of k) A) (t ^ 2)) x ≫ ε =
    (Lie.adjointAction G).act (unitPoint (C := CommAlgCat.of (CommRingCat.of k) A) t ≫
      (principalGm p).hom.hom) ((Lie.dilationAction G).act
        (unitPoint (C := CommAlgCat.of (CommRingCat.of k) A) (t ^ 2)) (x ≫ ε)) := by
  obtain ⟨v, rfl⟩ := ((kostantCoordinates k G p hg χ hχ δ).1 A).1.2 x
  rw [kostantPoint_dilate hχ, kostantPoint_section p χ hε, kostantPoint_section p χ hε,
    Lie.dilationAction_act_vectorPoints, Lie.adjointAction_act_vectorPoints]
  unfold unitPoint
  erw [MulEquiv.apply_symm_apply, vector]

end KostantSquare

variable {p} {χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum}
  {ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G}

/-- Equivariance of the Kostant section for the square action on the base
and the square homothety combined with the principal cocharacter. -/
theorem IsKostantSection.square (hε : IsKostantSection p χ ε) (hg : GoodCharacteristic k p.base)
    (hχ : IsCharacteristicMap p χ) (δ : ToralDilation k p.rootDatum)
    {T : Over (Spec (CommRingCat.of k))} (t : T ⟶ (Gm (Spec (CommRingCat.of k))).X)
    (x : T ⟶ toralBase k p.rootDatum) :
    δ.baseAction.act (t ^ 2) x ≫ ε = (Lie.adjointAction G).act (t ≫ (principalGm p).hom.hom)
      ((Lie.dilationAction G).act (t ^ 2) (x ≫ ε)) := by
  apply Langlands.AlgebraicGeometry.AffinePoints.over_hom_ext (R := k)
  intro A _ _ g
  rw [← Category.assoc, SchemeAction.naturality, SchemeAction.naturality,
    SchemeAction.naturality, ← Category.assoc, ← Category.assoc, MonObj.comp_pow]
  let e := Gm.affinePointsEquiv (R := CommRingCat.of A)
    ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A))).hom
  have he := KostantSquare.affine hg hχ hε δ (e (g ≫ t)) (g ≫ x)
  rw [← map_pow] at he
  unfold unitPoint at he
  erw [e.symm_apply_apply, e.symm_apply_apply] at he
  exact he

end Langlands.Ngo
