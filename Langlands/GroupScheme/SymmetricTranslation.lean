import Langlands.GroupScheme.HenselianDvrSmoothTranslation
import Langlands.AlgebraicGeometry.FibreDenseOpenPullback

/-! # Symmetric translation into fibre-dense opens -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry TopologicalSpace
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.PointTopology

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.GroupScheme.SymmetricTranslation

/-- Translation by a scalar-extended section commutes with the pullback projection. -/
theorem mulRight_hom_fst {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    (a : Over.mk (𝟙 S) ⟶ G.X) (a' : Over.mk (𝟙 T) ⟶ ((baseChange b).obj G).X)
    (ha : a'.left ≫ pullback.fst G.X.hom b = b ≫ a.left) :
    (GrpObj.mulRight a').hom.left ≫ pullback.fst G.X.hom b =
      pullback.fst G.X.hom b ≫ (GrpObj.mulRight a).hom.left := by
  let H := (baseChange b).obj G
  let W := (Over.map b).obj H.X
  let e := baseChangePointsEquiv b G H.X
  let j : W ⟶ G.X := e (𝟙 H.X)
  have hj : j.left = pullback.fst G.X.hom b := by
    change 𝟙 _ ≫ pullback.fst _ _ = _
    exact Category.id_comp _
  have hconst : e (toUnit H.X ≫ a') = toUnit W ≫ a := by
    apply Over.OverMorphism.ext
    rw [baseChangePointsEquiv_left]
    change (H.X.hom ≫ a'.left) ≫ pullback.fst G.X.hom b =
      (H.X.hom ≫ b) ≫ a.left
    rw [Category.assoc, ha, Category.assoc]
  have he : e (GrpObj.mulRight a').hom = j ≫ (GrpObj.mulRight a).hom := by
    change e ((𝟙 H.X) * (toUnit H.X ≫ a')) = j ≫ ((𝟙 G.X) * (toUnit G.X ≫ a))
    rw [map_mul, hconst, MonObj.comp_mul, Category.comp_id, comp_toUnit_assoc]
  rw [← baseChangePointsEquiv_left, he, Over.comp_left, hj]

/-- Inverse translations commute with the same projection. -/
theorem mulRight_inv_fst {S T : Scheme.{u}} (b : T ⟶ S) (G : GroupScheme S)
    (a : Over.mk (𝟙 S) ⟶ G.X) (a' : Over.mk (𝟙 T) ⟶ ((baseChange b).obj G).X)
    (ha : a'.left ≫ pullback.fst G.X.hom b = b ≫ a.left) :
    (GrpObj.mulRight a').inv.left ≫ pullback.fst G.X.hom b =
      pullback.fst G.X.hom b ≫ (GrpObj.mulRight a).inv.left := by
  let i := (Over.forget S).mapIso (GrpObj.mulRight a)
  let i' := (Over.forget T).mapIso (GrpObj.mulRight a')
  let q := pullback.fst G.X.hom b
  have h : i'.hom ≫ q = q ≫ i.hom := mulRight_hom_fst b G a a' ha
  change i'.inv ≫ q = q ≫ i.inv
  rw [← cancel_mono i.hom, Category.assoc, ← h, i'.inv_hom_id_assoc,
    Category.assoc, i.inv_hom_id]
  exact (Category.comp_id q).symm

private theorem point_comp_leftMul {S : Scheme.{u}} (G : GroupScheme S)
    (a p : Over.mk (𝟙 S) ⟶ G.X) :
    p ≫ FiniteIndexTransfer.leftMul G a = a ≫ (GrpObj.mulRight p).hom := by
  rw [FiniteIndexTransfer.comp_leftMul]
  have hu : toUnit (Over.mk (𝟙 S)) = 𝟙 _ := by
    apply Over.OverMorphism.ext
    rfl
  change (toUnit _ ≫ a) * p = a ≫ ((𝟙 G.X) * (toUnit G.X ≫ p))
  rw [MonObj.comp_mul, Category.comp_id, comp_toUnit_assoc, hu, Category.id_comp, Category.id_comp]

/-- Parameters from a family dense on a nonempty open suffice to move a point into a
fibre-dense open by both the translation and its inverse. -/
theorem exists_symmetric_mulRight_of_dense {k : Type u} [Field k]
    (G : GroupScheme (Spec (CommRingCat.of k)))
    (P : Set (RationalPoint k G.X)) (V U : G.X.left.Opens)
    (hV : (V : Set G.X.left).Nonempty)
    (hP : (V : Set G.X.left) ⊆ closure (⋃ p : P, Set.range p.1.left))
    (hU : FibreGenerizationDense G.X.hom (U : Set G.X.left)) (x : G.X.left) :
    ∃ p ∈ P, p.left (IsLocalRing.closedPoint k) ∈ V ∧
      (GrpObj.mulRight p).hom.left x ∈ U ∧ (GrpObj.mulRight p).inv.left x ∈ U := by
  let K := G.X.left.residueField x
  let s := G.X.left.fromSpecResidueField x
  let : Algebra k K := (Spec.homEquiv (s ≫ G.X.hom)).hom.toAlgebra
  let b := Spec.algebraMap k K
  have hb : s ≫ G.X.hom = b := (Spec.homEquiv.symm_apply_apply _).symm
  let H := (baseChange b).obj G
  let q : H.X.left ⟶ G.X.left := pullback.fst G.X.hom b
  let a₀ : Over.mk b ⟶ G.X := Over.homMk s hb
  let a : RationalPoint K H.X := (baseChangeBasePointsEquiv b G).symm a₀
  let τ := FiniteIndexTransfer.leftMul H a
  have : IsIso τ.left := inferInstanceAs (IsIso ((Over.forget _).map τ))
  have : IsIso (ι[H.X]).left := inferInstanceAs (IsIso ((Over.forget _).map (ι[H.X])))
  let A := τ.left ⁻¹ᵁ (q ⁻¹ᵁ U)
  let B := A ⊓ (ι[H.X]).left ⁻¹ᵁ A
  have hqU : Dense (q ⁻¹' (U : Set G.X.left)) :=
    (hU.preimage_of_isPullback (IsPullback.of_hasPullback G.X.hom b)).dense
  have hA : Dense (A : Set H.X.left) := hqU.preimage τ.left.isOpenMap
  have hB : Dense (B : Set H.X.left) :=
    hA.inter_of_isOpen_left (hA.preimage (ι[H.X]).left.isOpenMap) A.isOpen
  have hVq : (q ⁻¹' (V : Set G.X.left)).Nonempty := by
    have : Surjective b := ⟨fun z ↦ ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩
    obtain ⟨v, hv⟩ := hV
    obtain ⟨w, hw⟩ := q.surjective v
    exact ⟨w, by change q w ∈ V; rwa [hw]⟩
  obtain ⟨z, hzV, hzB⟩ := hB.inter_open_nonempty _ (q ⁻¹ᵁ V).isOpen hVq
  have hcover : q ⁻¹' (V : Set G.X.left) ⊆
      closure (⋃ p : P, Set.range (geometricRationalPoint (K := K) G.X p.1).left) := by
    have hP' := Set.preimage_mono (f := q) hP
    have hEq : q ⁻¹' (⋃ p : P, Set.range p.1.left) =
        ⋃ p : P, Set.range (geometricRationalPoint (K := K) G.X p.1).left := by
      rw [Set.preimage_iUnion]
      congr 1
      funext p
      exact (range_geometricRationalPoint (K := K) G.X p.1).symm
    rwa [q.isOpenMap.preimage_closure_eq_closure_preimage q.continuous, hEq] at hP'
  obtain ⟨w, hw, hwP⟩ := mem_closure_iff.mp (hcover hzV)
    (q ⁻¹ᵁ V ⊓ B : H.X.left.Opens) (q ⁻¹ᵁ V ⊓ B).isOpen ⟨hzV, hzB⟩
  obtain ⟨p, y, rfl⟩ := Set.mem_iUnion.mp hwP
  let pK : RationalPoint K H.X := geometricRationalPoint (K := K) G.X p.1
  have hpK : pK.left ≫ q = b ≫ p.1.left := geometricRationalPoint_fst G.X p.1
  have hay : q (a.left y) = x := by
    have h := (baseChangeBasePointsEquiv_left b G a).symm.trans
      (congrArg Over.Hom.left ((baseChangeBasePointsEquiv b G).apply_symm_apply a₀))
    have h' := congrArg (fun f : Spec (CommRingCat.of K) ⟶ G.X.left ↦ f y) h
    exact h'.trans (Scheme.fromSpecResidueField_apply _ _)
  have hpos : q (τ.left (pK.left y)) = (GrpObj.mulRight p.1).hom.left x := by
    have e := congrArg Over.Hom.left (point_comp_leftMul H a pK)
    have h := congrArg (fun f : Spec (CommRingCat.of K) ⟶ H.X.left ↦ q (f y)) e
    change q (τ.left (pK.left y)) = q ((GrpObj.mulRight pK).hom.left (a.left y)) at h
    rw [h, ← Scheme.Hom.comp_apply, mulRight_hom_fst b G p.1 pK hpK,
      Scheme.Hom.comp_apply, hay]
  have hneg : q (τ.left ((ι[H.X]).left (pK.left y))) = (GrpObj.mulRight p.1).inv.left x := by
    have e := congrArg Over.Hom.left (point_comp_leftMul H a (pK ≫ ι[H.X]))
    have h := congrArg (fun f : Spec (CommRingCat.of K) ⟶ H.X.left ↦ q (f y)) e
    change q (τ.left ((ι[H.X]).left (pK.left y))) =
      q ((GrpObj.mulRight pK).inv.left (a.left y)) at h
    rw [h, ← Scheme.Hom.comp_apply, mulRight_inv_fst b G p.1 pK hpK,
      Scheme.Hom.comp_apply, hay]
  have hpV : p.1.left (IsLocalRing.closedPoint k) ∈ V := by
    have eq := congrArg (fun f : Spec (CommRingCat.of K) ⟶ G.X.left ↦ f y) hpK
    change q (pK.left y) = p.1.left (b y) at eq
    rw [Subsingleton.elim (b y) (IsLocalRing.closedPoint k)] at eq
    rw [← eq]
    exact hw.1
  exact ⟨p.1, p.2, hpV, hpos ▸ hw.2.1, hneg ▸ hw.2.2⟩

end Langlands.GroupScheme.SymmetricTranslation
