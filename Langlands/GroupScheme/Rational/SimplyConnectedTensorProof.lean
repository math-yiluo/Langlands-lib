import Langlands.GroupScheme.Rational.TypeA2PowerWeilProduct
import Langlands.GroupScheme.CentralIsogeny.CommutingLifts
import Langlands.GroupScheme.Reductive.DirectProductProof
import Langlands.GroupScheme.SimplyConnected.HomLift

/-! # Simple connectedness of a direct product over a field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 800000 in
/-- The direct product of two simply connected groups over a field is simply connected. -/
theorem simplyConnectedTensor : SimplyConnectedTensorStatement.{u} := by
  intro k _ H K hH hK
  have hHK := DirectProduct.isSemisimple_tensor hH.isSemisimple hK.isSemisimple
  refine ⟨hHK, ?_⟩
  intro C q hC hq
  let : IsAffineHom (H ⊗ K).X.hom := hHK.isConnectedReductive.isAffineHom
  let hsep : IsSeparated (H ⊗ K).X.hom := inferInstance
  let i : H ⟶ H ⊗ K := lift (𝟙 H) (0 : H ⟶ K)
  let j : K ⟶ H ⊗ K := lift (0 : K ⟶ H) (𝟙 K)
  let a := SimplyConnectedHomLift.liftHom i q hq hH hC.isConnectedReductive hsep
  let b := SimplyConnectedHomLift.liftHom j q hq hK hC.isConnectedReductive hsep
  have ha : a ≫ q = i :=
    SimplyConnectedHomLift.liftHom_comp i q hq hH hC.isConnectedReductive hsep
  have hb : b ≫ q = j :=
    SimplyConnectedHomLift.liftHom_comp j q hq hK hC.isConnectedReductive hsep
  let : IsFinite (kernel q).X.hom := hq.kernel_isFinite
  have hcomm := commute_of_finiteKernel q a b hH.isSemisimple.isConnectedReductive
    hK.isSemisimple.isConnectedReductive (by
      intro T x y
      rw [ha, hb]
      apply (@commute_iff_eq (T ⟶ (H ⊗ K).X) _ _ _).2
      apply CartesianMonoidalCategory.hom_ext <;>
        simp only [i, j, MonObj.mul_comp, Grp.lift_hom, Mon.lift_hom, Category.assoc,
          lift_fst, lift_snd, Grp.id_hom_hom, Category.comp_id, Grp.zero_hom, Mon.zero_hom,
          ← Hom.one_def, MonObj.comp_one, mul_one, one_mul])
  let s := commutingSubgroupMultiplicationHom a b hcomm
  have hs : s ≫ q = 𝟙 (H ⊗ K) := by
    apply Grp.hom_ext
    let q₀ : C.X ⟶ (H ⊗ K).X := q.hom.hom
    let : IsMonHom q₀ := q.hom.isMonHom_hom
    change subgroupMultiplication a b ≫ q₀ = 𝟙 (H.X ⊗ K.X)
    have ha' : a.hom.hom ≫ q₀ = i.hom.hom := by
      change a.hom.hom ≫ q.hom.hom = _
      rw [← Grp.comp_hom_hom, ha]
    have hb' : b.hom.hom ≫ q₀ = j.hom.hom := by
      change b.hom.hom ≫ q.hom.hom = _
      rw [← Grp.comp_hom_hom, hb]
    rw [subgroupMultiplication, MonObj.mul_comp _ _ q₀]
    simp only [Category.assoc, ha', hb']
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [i, j, MonObj.mul_comp, Grp.lift_hom, Mon.lift_hom, Category.assoc,
        lift_fst, lift_snd, Grp.id_hom_hom, Category.comp_id, Grp.zero_hom, Mon.zero_hom,
        ← Hom.one_def, MonObj.comp_one, mul_one, one_mul, Category.id_comp]
  refine ⟨⟨s, ?_, hs⟩⟩
  apply hq.cancel_of_connectedReductive hC.isConnectedReductive
  simp [Category.assoc, hs]

end Langlands.GroupScheme
