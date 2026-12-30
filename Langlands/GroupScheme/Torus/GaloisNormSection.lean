import Langlands.GroupScheme.Torus.GaloisNormSmoothnessProof
import Langlands.GroupScheme.Torus.AffineWeilRestrictionTorus
import Langlands.GroupScheme.Torus.WeightBaseChange
import Langlands.GroupScheme.Torus.Geometry
import Langlands.GroupScheme.ConnectedKernelGeometry
import Langlands.GroupScheme.Dynamic.BaseConnectedProof

/-! # A scheme section of the Galois norm over the extension -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.GroupScheme.GaloisNorm

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

/-- A scheme section suffices here. It need not preserve the group law. -/
theorem geometry_of_section {k : Type u} [Field k]
    {G H : GroupScheme (Spec (CommRingCat.of k))} [ConnectedSpace G.X.left]
    (q : G ⟶ H) (s : H.X ⟶ G.X) (hs : s ≫ q.hom.hom = 𝟙 H.X) :
    Surjective q.hom.hom.left ∧ GeometricallyConnected q.hom.hom.left := by
  have : Surjective q.hom.hom.left := by
    have : Surjective (s.left ≫ q.hom.hom.left) := by
      rw [← Over.comp_left, hs, Over.id_left]
      infer_instance
    exact Surjective.of_comp s.left _
  let r := (𝟙 G.X) * (q.hom.hom ≫ s)⁻¹
  have hr : r ≫ q.hom.hom = 1 := by
    unfold r
    rw [MonObj.mul_comp, GrpObj.inv_comp, Category.id_comp,
      Category.assoc, hs, Category.comp_id, mul_inv_cancel]
  let p := (kernelPointsEquiv q G.X).symm ⟨r,hr⟩
  have hp : p ≫ (kernelι q).hom.hom = r :=
    congrArg Subtype.val ((kernelPointsEquiv q G.X).apply_symm_apply ⟨r,hr⟩)
  let i := (kernelι q).hom.hom
  have hi : i ≫ q.hom.hom = 1 := by
    simpa only [Category.id_comp] using
      (show (𝟙 (kernel q).X ≫ i) ≫ q.hom.hom = 1 from
        (kernelPointsEquiv q _ (𝟙 (kernel q).X)).property)
  let a := i * ((1 : (kernel q).X ⟶ H.X) ≫ s)
  have ha : a ≫ q.hom.hom = 1 := by
    unfold a
    rw [MonObj.mul_comp, hi, Category.assoc, hs, Category.comp_id, one_mul]
  have hsec : a ≫ p = 𝟙 _ := by
    apply (cancel_mono (kernelι q).hom.hom).mp
    rw [Category.assoc, hp, Category.id_comp]
    unfold r
    rw [MonObj.comp_mul, GrpObj.comp_inv, Category.comp_id, ← Category.assoc, ha]
    exact mul_inv_cancel_right i _
  have : Surjective p.left := by
    have : Surjective (a.left ≫ p.left) := by
      rw [← Over.comp_left, hsec, Over.id_left]
      infer_instance
    exact Surjective.of_comp a.left _
  have : ConnectedSpace (kernel q).X.left := this.surj.connectedSpace p.left.continuous
  have := DynamicBaseConnected.geometricallyConnected_of_connected (kernel q)
  exact ⟨inferInstance, geometricallyConnected_of_geometricallyConnected_kernel q⟩

variable (k L : Type u) [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] [IsGalois k L]
    (T : CommGroupScheme (Spec (CommRingCat.of k))) [IsAffine T.X.left]

open Langlands.Algebra.SeparableTensor

/-- Lift a point by supporting it on the identity factor of the tensor algebra.
This is the single-coordinate version of the product calculation in
`GaloisNormSmoothnessProof`. -/
theorem tensor_norm_surjective (A : Type u) [CommRing A] [Algebra L A] [Algebra k A]
    [IsScalarTower k L A] : Function.Surjective (TensorGaloisPoint.norm k L A T) := by
  classical
  intro x
  let h := embeddingEvaluationStatement k L L
    (fun z => Normal.splits (inferInstance : Normal k L) z)
  let d := WeilGm.decompositionTensorEquiv k L L A (L →ₐ[k] L)
    (WeilGm.embeddingDecomposition k L L h)
  let D : L ⊗[k] A ≃ₐ[k] ((L →ₐ[k] L) → A) := AlgEquiv.ofRingEquiv (f := d) (by
    intro c
    ext τ
    change d ((algebraMap k L c) ⊗ₜ[k] (1 : A)) τ = _
    simp [d, Algebra.smul_def]
    exact (IsScalarTower.algebraMap_apply k L A c).symm)
  let u (τ : L →ₐ[k] L) : Lie.AffinePoints T.toGrp A := if τ = AlgHom.id k L then x else 1
  let z := (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom
    (AlgHom.pi fun τ => (CocharacterDatum.coord (u τ)).hom)).op ≫
      (CocharacterDatum.coordIso T.toGrp).hom
  let y := Lie.affineMap T.toGrp D.symm.toAlgHom z
  let ev := tensorCoordinate (IsScalarTower.toAlgHom k L A) (AlgHom.id k L)
  have hev : ev.comp Algebra.TensorProduct.includeRight = AlgHom.id k A := by
    ext a
    simp [ev, Algebra.TensorProduct.includeRight_apply]
  have hy (σ : L ≃ₐ[k] L) :
      Lie.affineMap T.toGrp ev (TensorGaloisPoint.conjugate k L A T.toGrp σ y) =
        u σ.toAlgHom := by
    let pr := Pi.evalAlgHom k (fun _ : L →ₐ[k] L => A) σ.toAlgHom
    have hc : ev.comp (TensorGaloisPoint.coefficientConjugate k L A σ) =
        pr.comp D.toAlgHom := by
      apply AlgHom.ext
      intro w
      change ev (TensorGaloisPoint.coefficientConjugate k L A σ w) = d w σ.toAlgHom
      rw [show d w σ.toAlgHom = _ from WeilGm.embeddingDecompositionTensorEquiv_apply k L L h A w σ.toAlgHom]
      induction w using TensorProduct.inductionOn with
      | tmul b a => simp [ev]
      | add w w' hw hw' => simp only [map_add, hw, hw']
    rw [TensorGaloisPoint.conjugate, ← Lie.affineMap_comp, hc, Lie.affineMap_comp]
    unfold y
    rw [← Lie.affineMap_comp]
    apply CocharacterDatum.coord_injective
    rw [CocharacterDatum.coord_affineMap]
    apply CommAlgCat.hom_ext
    ext c
    simp [z, CocharacterDatum.coord, pr]
  refine ⟨y, ?_⟩
  have he := congrArg (Lie.affineMap T.toGrp ev) (TensorGaloisPoint.extend_norm k L A T y)
  rw [TensorGaloisPoint.extend, ← Lie.affineMap_comp, hev, Lie.affineMap_id, map_prod] at he
  rw [he, Finset.prod_eq_single_of_mem 1 (Finset.mem_univ _)]
  · rw [hy]
    exact ite_eq_left rfl
  · intro σ _ hσ
    rw [hy]
    have hn : σ.toAlgHom ≠ AlgHom.id k L :=
      fun heq => hσ (AlgEquiv.ext fun x => DFunLike.congr_fun heq x)
    exact ite_eq_right hn

variable [IsAffine (GaloisPointComparison.baseChanged k L T.toGrp).X.left]
    [LocallyOfFiniteType (GaloisPointComparison.baseChanged k L T.toGrp).X.hom]

local notation "T₁" => GaloisPointComparison.baseChanged k L T.toGrp
local notation "W" => AffineWeil.groupScheme k L T₁

/-- The base-changed norm has a section on underlying schemes. -/
theorem exists_section :
    ∃ s : (T₁).X ⟶ (GaloisPointComparison.baseChanged k L W).X,
      s ≫ ((GroupScheme.baseChange (algebraBaseMap k L)).map (norm k L T)).hom.hom =
        𝟙 (T₁).X := by
  let A := CocharacterDatum.coordAlgebra T₁
  let : Algebra k A := Algebra.compHom A (algebraMap k L)
  let : IsScalarTower k L A := IsScalarTower.of_algebraMap_eq' rfl
  let x := CocharacterDatum.coordIso T₁
  obtain ⟨y,hy⟩ := tensor_norm_surjective k L T A
    (Lie.affineBaseChangeEquiv k L T.toGrp A x.hom)
  let w := (AffineWeil.pointsEquiv k L T₁ A).symm
    ((Lie.affineBaseChangeEquiv k L T.toGrp (L ⊗[k] A)).symm y)
  let z := (Lie.affineBaseChangeEquiv k L W A).symm w
  refine ⟨x.inv ≫ z, ?_⟩
  rw [Category.assoc, Iso.inv_comp_eq, Category.comp_id]
  apply (Lie.affineBaseChangeEquiv k L T.toGrp A).injective
  rw [Lie.affineBaseChangeEquiv_target]
  unfold z
  rw [MulEquiv.apply_symm_apply, norm_affinePoints]
  unfold w
  rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply, hy]

/-- Surjectivity and geometric connectedness after passage to the splitting field. -/
theorem baseChange_geometry (ht : IsSplitTorus T₁) :
    Surjective ((GroupScheme.baseChange (algebraBaseMap k L)).map (norm k L T)).hom.hom.left ∧
    GeometricallyConnected ((GroupScheme.baseChange (algebraBaseMap k L)).map
      (norm k L T)).hom.hom.left := by
  obtain ⟨s,hs⟩ := exists_section k L T
  have hW := AffineWeil.isTorus_restriction k L T₁ ht.isTorus
  have : ConnectedSpace (GaloisPointComparison.baseChanged k L W).X.left :=
    (hW.baseChange (K := L)).connectedSpace
  exact geometry_of_section (G := GaloisPointComparison.baseChanged k L W)
    ((GroupScheme.baseChange (algebraBaseMap k L)).map (norm k L T)) s hs

end Langlands.GroupScheme.GaloisNorm
