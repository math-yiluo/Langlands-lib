import Langlands.GroupScheme.Examples.HermitianRootUnitRelativeRoots
import Langlands.GroupScheme.Absolute.RegularCocharacterBorel
import Langlands.GroupScheme.Reductive.SpecialLinear
import Langlands.GroupScheme.Torus.MaximalBaseChangeForwardReduction
import Langlands.GroupScheme.Rational.TorusCentralizerConjugacy
import Langlands.GroupScheme.Rational.TorusCentralizer
import Langlands.GroupScheme.Absolute.MaximalRankRadicalTorusIntersectionOfComplement

/-! # The centralizer of the split diagonal cocharacter of the weighted Hermitian `SU_3` -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme.HermitianRoot.SchemeModel

open SU3Root Langlands.Shimura.AlgebraInvolution.SchemeModel

/-! ### Regularity of `diag(t, 1, t⁻¹)` in `SL_3` -/

section SpecialLinear

variable (K : Type u) [Field K]

/-- The exponents `1, 0, -1` of `diag(t, 1, t⁻¹)` at the three indices are pairwise distinct. -/
theorem unitWeight_injective : Function.Injective unitWeight := by
  rintro (⟨⟩ | ⟨⟩ | ⟨⟩) (⟨⟩ | ⟨⟩ | ⟨⟩) h <;> simp_all [unitWeight]

/-- **Regularity.** The cocharacter `t ↦ diag(t, 1, t⁻¹)` of the diagonal torus of `SL_3` is
regular: a root `x - y` with `x ≠ y` pairs with it to `unitWeight x - unitWeight y ≠ 0`. -/
theorem isRegularCocharacter_unitCochar :
    IsRegularCocharacter
      (SpecialLinear.diagonalTorus (Sum.inl () : Index Unit) (CommRingCat.of K))
      (unitCochar K) := by
  intro α hα
  obtain ⟨x, y, hxy⟩ := SpecialLinear.exists_coord_of_mem_roots hα
  have hne : x ≠ y := by
    rintro rfl
    apply hα.1
    rw [sub_self] at hxy
    exact (LinearEquiv.map_eq_zero_iff (GeneralLinear.characterCoordEquiv _ K)).mp hxy
  rw [GeneralLinear.latticePairing_coord, hxy, cocharacterCoordEquiv_unitCochar]
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib,
    sum_weightCoord_mul_unitCocharCoord]
  exact sub_ne_zero.mpr (unitWeight_injective.ne hne)

/-- **The centralizer of `diag(t, 1, t⁻¹)`.** The dynamic centralizer in `SL_3` of the
cocharacter `t ↦ diag(t, 1, t⁻¹)` is the diagonal torus. -/
theorem centralizer_unitCochar :
    Dynamic.centralizer (CommGroupScheme.groupHom (unitCochar K) ≫
        SpecialLinear.diagonalTorus (Sum.inl () : Index Unit) (CommRingCat.of K)) =
      SubgroupFunctor.range
        (SpecialLinear.diagonalTorus (Sum.inl () : Index Unit) (CommRingCat.of K)) :=
  centralizer_comp_eq_range_of_isRegular
    (SpecialLinear.isConnectedReductive K (Index Unit) (Sum.inl ()))
    (SpecialLinear.isSplitTorus_diagonalTorus (Index Unit) (Sum.inl ()) K) _
    (SpecialLinear.isMaximalTorus_diagonalTorus (Sum.inl ()) K) _
    (isRegularCocharacter_unitCochar K)

end SpecialLinear

/-! ### The centralizer of the split torus of the weighted Hermitian `SU_3` -/

variable (k L : Type u) [Field k] [Field L] [Algebra k L]
  [Algebra.IsQuadraticExtension k L] [Algebra.IsSeparable k L]
  (H : DiagonalForm (fieldInvolution k L) Unit)
  (w : Unit → Lˣ) (hw : ∀ i, (w i : L) = H.weight i)

/-- The base change to `Spec L` of the split diagonal cocharacter, followed by the splitting
`G_L ≅ SL_3`, is the identification `(G_m)_L ≅ G_m` followed by `t ↦ diag(t, 1, t⁻¹)` in the
diagonal torus. -/
theorem baseChange_cocharacter_splittingIso :
    (GroupScheme.baseChange (scalarBaseMap k L)).map (cocharacter k L H w hw) ≫
        (splittingIso k L H w hw).hom =
      (Gm.baseChangeIso (scalarBaseMap k L)).hom ≫
        (CommGroupScheme.groupHom (unitCochar L) ≫
          SpecialLinear.diagonalTorus (Sum.inl () : Index Unit) (CommRingCat.of L)) := by
  rw [← baseChangeCocharacter_splittingIso k L H w hw, baseChangeCocharacter, Category.assoc,
    Iso.hom_inv_id_assoc]

variable {k L H w hw}

/-- If `j : Z ⟶ G` represents the centralizer of the split diagonal cocharacter, then after base
change to `Spec L` and the splitting `G_L ≅ SL_3` it represents the image of the diagonal
torus. -/
theorem isRepresentedBy_range_diagonalTorus
    {Z : GroupScheme (Spec (CommRingCat.of k))} {j : Z ⟶ groupScheme k L H w hw}
    (hj : (torusCentralizer (cocharacter k L H w hw)).IsRepresentedBy j) :
    (SubgroupFunctor.range
        (SpecialLinear.diagonalTorus (Sum.inl () : Index Unit) (CommRingCat.of L))).IsRepresentedBy
      ((GroupScheme.baseChange (scalarBaseMap k L)).map j ≫ (splittingIso k L H w hw).hom) := by
  have h1 := hj.baseChange (scalarBaseMap k L)
  rw [← torusCentralizer_baseChange] at h1
  have h2 := h1.torusCentralizer_of_iso_square (Gm.baseChangeIso (scalarBaseMap k L))
    (splittingIso k L H w hw) (baseChange_cocharacter_splittingIso k L H w hw)
  rwa [torusCentralizer_gm_eq_dynamicCentralizer, centralizer_unitCochar] at h2

/-- The base change to `Spec L` of a representative of the centralizer of the split diagonal
cocharacter is isomorphic to the diagonal torus of `SL_3`. -/
def centralizerSplitIso
    {Z : GroupScheme (Spec (CommRingCat.of k))} {j : Z ⟶ groupScheme k L H w hw}
    (hj : (torusCentralizer (cocharacter k L H w hw)).IsRepresentedBy j) :
    (GroupScheme.baseChange (scalarBaseMap k L)).obj Z ≅
      (splitTorus.commGroupScheme (Spec (CommRingCat.of L))
        (ULift.{u} (SpecialLinear.OffPivot (Sum.inl () : Index Unit)))).toGrp :=
  (isRepresentedBy_range_diagonalTorus hj).isoOfIsRepresentedBy
    (IsClosedSubgroup.isRepresentedBy_range
      (SpecialLinear.isClosedSubgroup_diagonalTorus (Index Unit) (Sum.inl ()) L))

/-- The isomorphism `centralizerSplitIso` is compatible with the inclusions into `SL_3`. -/
theorem centralizerSplitIso_hom_comp
    {Z : GroupScheme (Spec (CommRingCat.of k))} {j : Z ⟶ groupScheme k L H w hw}
    (hj : (torusCentralizer (cocharacter k L H w hw)).IsRepresentedBy j) :
    (centralizerSplitIso hj).hom ≫
        SpecialLinear.diagonalTorus (Sum.inl () : Index Unit) (CommRingCat.of L) =
      (GroupScheme.baseChange (scalarBaseMap k L)).map j ≫ (splittingIso k L H w hw).hom :=
  SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp _ _

/-- **The centralizer is a torus.** Every representative of the centralizer of the split
diagonal cocharacter `t ↦ diag(t, 1, t⁻¹)` of the weighted Hermitian `SU_3` is a torus: it
splits over `L`. -/
theorem isTorus_of_isRepresentedBy_torusCentralizer
    {Z : GroupScheme (Spec (CommRingCat.of k))} {j : Z ⟶ groupScheme k L H w hw}
    (hj : (torusCentralizer (cocharacter k L H w hw)).IsRepresentedBy j) : IsTorus Z :=
  ⟨L, inferInstance, inferInstance, IsSplitTorus.of_iso (centralizerSplitIso hj)
    (SpecialLinear.isSplitTorus_diagonalTorus (Index Unit) (Sum.inl ()) L)⟩

end Langlands.GroupScheme.HermitianRoot.SchemeModel
