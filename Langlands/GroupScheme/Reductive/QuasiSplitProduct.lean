import Langlands.GroupScheme.Absolute.AlgebraicClosureBaseChange
import Langlands.GroupScheme.Absolute.GeometricBorelDescent
import Langlands.GroupScheme.Adjoint.SecondCenterReductive
import Langlands.GroupScheme.Absolute.QuotientNormalizer
import Langlands.GroupScheme.Absolute.RationalPointClosureSolvable
import Langlands.GroupScheme.HomImage
import Langlands.GroupScheme.HomScheme.GraphBaseChange
import Langlands.GroupScheme.Reductive.DirectProductProof

/-! # Geometric Borel subgroups in a direct product -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

universe u

namespace Langlands.GroupScheme

variable {k : Type u} [Field k]
    {G H B C : GroupScheme (Spec (CommRingCat.of k))} {i : B ⟶ G} {j : C ⟶ H}

private theorem tensor_closed (hi : IsClosedSubgroup i) (hj : IsClosedSubgroup j) :
    IsClosedSubgroup (i ⊗ₘ j) := by
  have : IsClosedImmersion i.hom.hom.left := hi
  have : IsClosedImmersion j.hom.hom.left := hj
  change IsClosedImmersion (i.hom.hom ⊗ₘ j.hom.hom).left
  exact ImageGeneration.isClosedImmersion_tensorHom_left _ _

section AlgebraicallyClosed

variable [IsAlgClosed k]

/-- A smooth connected solvable group mapping to an affine group with
image containing a Borel maps through that Borel. -/
def IsBorelSubgroup.factorSolvable [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    (hi : IsBorelSubgroup i) {A : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom A.X.hom] [Smooth A.X.hom] [ConnectedSpace A.X.left]
    (hA : IsSolvableGroupScheme A) (p : A ⟶ G) (a : B ⟶ A) (ha : a ≫ p = i) :
    {r : A ⟶ B // r ≫ i = p} := by
  apply Classical.choice
  obtain ⟨D, d, f, hd, hf, _, hs, _, hl, hsm, hc, _⟩ := HomImage.exists_image p
  have : Group.IsSolvable (Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ A.X) :=
    (isSolvableGroupScheme_iff_isSolvable_points A).mp hA
  let T := Over.mk (𝟙 (Spec (CommRingCat.of k)))
  let m : (T ⟶ A.X) →* (T ⟶ D.X) := ((yonedaGrp.map f).app (op T)).hom
  have hv : IsSolvableGroupScheme D :=
    (isSolvableGroupScheme_iff_isSolvable_points D).mpr
      (Group.isSolvable_of_surjective (f := m) (rationalPoints_surjective f))
  have he : (a ≫ f) ≫ d = i := by rw [Category.assoc, hf, ha]
  have : IsIso (a ≫ f) := hi.maximal D d (a ≫ f) hd hsm hc hv he
  exact ⟨f ≫ inv (a ≫ f), by rw [← he, Category.assoc, IsIso.inv_hom_id_assoc, hf]⟩

private theorem tensor_solvable (hB : IsSolvableGroupScheme B) (hC : IsSolvableGroupScheme C) :
    IsSolvableGroupScheme (B ⊗ C) := by
  let T := Over.mk (𝟙 (Spec (CommRingCat.of k)))
  have : Group.IsSolvable (T ⟶ B.X) := (isSolvableGroupScheme_iff_isSolvable_points B).mp hB
  have : Group.IsSolvable (T ⟶ C.X) := (isSolvableGroupScheme_iff_isSolvable_points C).mp hC
  let p : (T ⟶ B.X ⊗ C.X) →* (T ⟶ B.X) := ((yonedaGrp.map (fst B C)).app (op T)).hom
  let q : (T ⟶ B.X ⊗ C.X) →* (T ⟶ C.X) := ((yonedaGrp.map (snd B C)).app (op T)).hom
  apply (isSolvableGroupScheme_iff_isSolvable_points (B ⊗ C)).mpr
  apply Group.isSolvable_of_isSolvable_injective (f := p.prod q)
  intro x y h
  apply CartesianMonoidalCategory.hom_ext
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

theorem IsBorelSubgroup.tensor_of_isAlgClosed
    [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType H.X.hom] [IsAffineHom H.X.hom]
    (hi : IsBorelSubgroup i) (hj : IsBorelSubgroup j) : IsBorelSubgroup (i ⊗ₘ j) := by
  have : IsClosedImmersion i.hom.hom.left := hi.isClosedSubgroup
  have : IsClosedImmersion j.hom.hom.left := hj.isClosedSubgroup
  have hB : IsAffineHom B.X.hom := by rw [← Over.w i.hom.hom]; infer_instance
  have hC : IsAffineHom C.X.hom := by rw [← Over.w j.hom.hom]; infer_instance
  obtain ⟨_, _, _, hint⟩ := smoothConnectedAffineGeometry.2 k B C hi.smooth hB hi.connectedSpace
    hj.smooth hC hj.connectedSpace
  let : Subsingleton (Spec (CommRingCat.of k)) := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  let : IrreducibleSpace (B.X ⊗ C.X).left :=
    GeometricallyIrreducible.irreducibleSpace_of_subsingleton (B.X ⊗ C.X).hom
  refine ⟨tensor_closed hi.isClosedSubgroup hj.isClosedSubgroup,
    smooth_tensor B.X C.X hi.smooth hj.smooth, inferInstanceAs (ConnectedSpace (B.X ⊗ C.X).left),
    tensor_solvable hi.isSolvableGroupScheme hj.isSolvableGroupScheme, ?_⟩
  intro A p a hp hsm hc hv ha
  have : IsClosedImmersion p.hom.hom.left := hp
  have : Mono p.hom.hom := Over.mono_of_mono_left _
  have : IsAffineHom (G ⊗ H).X.hom := SecondCenter.isAffineHom_tensor G.X H.X
  have : IsAffineHom A.X.hom := by
    rw [← Over.w p.hom.hom]
    infer_instance
  let f := hi.factorSolvable hv (p ≫ fst G H) (lift (𝟙 B) (Grp.homMk (toUnit B.X ≫ η[C.X])) ≫ a)
    (by rw [Category.assoc, ← Category.assoc a, ha, tensorHom_fst, ← Category.assoc,
      lift_fst, Category.id_comp])
  let g := hj.factorSolvable hv (p ≫ snd G H) (lift (Grp.homMk (toUnit C.X ≫ η[B.X])) (𝟙 C) ≫ a)
    (by rw [Category.assoc, ← Category.assoc a, ha, tensorHom_snd, ← Category.assoc,
      lift_snd, Category.id_comp])
  let r := lift f.val g.val
  have hr : r ≫ (i ⊗ₘ j) = p := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, tensorHom_fst, ← Category.assoc, lift_fst, f.property]
    · rw [Category.assoc, tensorHom_snd, ← Category.assoc, lift_snd, g.property]
  have : IsClosedImmersion (i ⊗ₘ j).hom.hom.left :=
    tensor_closed hi.isClosedSubgroup hj.isClosedSubgroup
  have : Mono (i ⊗ₘ j).hom.hom := Over.mono_of_mono_left _
  refine ⟨r, ?_, ?_⟩
  · have he : (a ≫ r) ≫ (i ⊗ₘ j) = 𝟙 _ ≫ (i ⊗ₘ j) := by
      rw [Category.assoc, hr, ha, Category.id_comp]
    exact Grp.hom_ext _ _ ((cancel_mono (i ⊗ₘ j).hom.hom).mp (congrArg (fun m => m.hom.hom) he))
  · have he : (r ≫ a) ≫ p = 𝟙 _ ≫ p := by rw [Category.assoc, ha, hr, Category.id_comp]
    exact Grp.hom_ext _ _ ((cancel_mono p.hom.hom).mp (congrArg (fun m => m.hom.hom) he))

end AlgebraicallyClosed

theorem IsGeometricBorelSubgroup.tensor (hG : IsConnectedReductive G)
    (hH : IsConnectedReductive H) (hi : IsGeometricBorelSubgroup i)
    (hj : IsGeometricBorelSubgroup j) : IsGeometricBorelSubgroup (i ⊗ₘ j) := by
  have : IsAffineHom (G ⊗ H).X.hom :=
    (DirectProduct.isConnectedReductive_tensor hG hH).isAffineHom
  apply isGeometricBorelSubgroup_of_baseChange_toAlgebraicClosure _
    (tensor_closed hi.1.isClosedSubgroup hj.1.isClosedSubgroup)
  have := hG.baseChange_toAlgebraicClosure.smooth
  have := hG.baseChange_toAlgebraicClosure.isAffineHom
  have := hH.baseChange_toAlgebraicClosure.smooth
  have := hH.baseChange_toAlgebraicClosure.isAffineHom
  let b := toAlgebraicClosure k
  let F := GroupScheme.baseChange b
  have he : F.map (i ⊗ₘ j) ≫ (baseChangeTensorIso b G H).hom =
      (baseChangeTensorIso b B C).hom ≫ (F.map i ⊗ₘ F.map j) := by
    apply CartesianMonoidalCategory.hom_ext
    · unfold F
      rw [Category.assoc, baseChangeTensorIso_hom_fst, ← Functor.map_comp, tensorHom_fst,
        Category.assoc, tensorHom_fst, ← Category.assoc, baseChangeTensorIso_hom_fst,
        Functor.map_comp]
    · unfold F
      rw [Category.assoc, baseChangeTensorIso_hom_snd, ← Functor.map_comp, tensorHom_snd,
        Category.assoc, tensorHom_snd, ← Category.assoc, baseChangeTensorIso_hom_snd,
        Functor.map_comp]
  have h := ((hi.2.tensor_of_isAlgClosed hj.2).iso_comp
    (baseChangeTensorIso b B C)).comp_iso (baseChangeTensorIso b G H).symm
  change IsBorelSubgroup (((baseChangeTensorIso b B C).hom ≫ (F.map i ⊗ₘ F.map j)) ≫
    (baseChangeTensorIso b G H).inv) at h
  rw [← he, Category.assoc, Iso.hom_inv_id, Category.comp_id] at h
  exact h

theorem IsQuasiSplit.tensor (hG : IsQuasiSplit G) (hH : IsQuasiSplit H) :
    IsQuasiSplit (G ⊗ H) := by
  obtain ⟨B, i, hi⟩ := hG.exists_isGeometricBorelSubgroup
  obtain ⟨C, j, hj⟩ := hH.exists_isGeometricBorelSubgroup
  exact ⟨DirectProduct.isConnectedReductive_tensor hG.isConnectedReductive hH.isConnectedReductive,
    B ⊗ C, i ⊗ₘ j, hi.tensor hG.isConnectedReductive hH.isConnectedReductive hj⟩

end Langlands.GroupScheme
