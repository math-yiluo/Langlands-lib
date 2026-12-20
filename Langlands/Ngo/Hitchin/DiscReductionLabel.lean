import Langlands.Ngo.Hitchin.BoundaryModification
import Langlands.GroupScheme.HenselianComponentsProof

/-! # Special fibre components and the labels of neutral reductions -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Langlands.GroupScheme Langlands.GroupScheme.IdentityComponent
open Langlands.GroupScheme.RelativeIdentityComponent
open scoped CategoryTheory.MonObj CategoryTheory.Obj Langlands.GroupScheme.HenselianComponents

namespace Langlands.Ngo.Hitchin.NeutralKernel.Support

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {k : Type u} [Field k] [IsAlgClosed k]
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom]
  {J K : CommGroupScheme X.left} [IsAffineHom K.X.hom] [Smooth K.X.hom]
  {i : J ⟶ K} (D : Support (X := X) K) (v : D.bad)

omit [IsAffineHom K.X.hom] in
private theorem exists_point_label (f : Spec (.of k) ⟶ X.left)
    (hf : f (basePoint k) = v.val) (c : D.C v) :
    ∃ a : Over.mk f ⟶ K.X, D.label v (a.left (basePoint k)) = c := by
  obtain ⟨g, hg⟩ : ∃ g : Spec (.of k) ⟶ Spec (X.left.residueField v.val),
      g ≫ X.left.fromSpecResidueField v.val = f := by
    rw [← hf]
    exact ⟨_, Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField k X.left f⟩
  obtain ⟨a, rfl⟩ := componentPointProjection_surjective (D.F v) c
  have ha : a.left ≫ K.X.hom.fiberι v.val ≫ K.X.hom =
      X.left.fromSpecResidueField v.val := by
    rw [Scheme.Hom.fiberι, pullback.condition, ← Category.assoc]
    exact (congrArg (· ≫ X.left.fromSpecResidueField v.val) (Over.w a)).trans
      (Category.id_comp _)
  refine ⟨Over.homMk (g ≫ a.left ≫ K.X.hom.fiberι v.val)
    (by rw [Category.assoc, Category.assoc, ha, hg]; rfl), ?_⟩
  change D.label v (K.X.hom.fiberι v.val (a.left (g (basePoint k)))) = _
  have he : g (basePoint k) = basePoint (X.left.residueField v.val) := Subsingleton.elim _ _
  rw [he, label_fiber]
  have := (closed_residue X v.val (D.closed v)).1
  have := D.lft v
  exact (componentPointQuotientEquiv (k := X.left.residueField v.val) (D.F v)).symm_apply_apply
    (componentPointProjection (D.F v) a)

variable {R : Type u} [CommRing R] [Algebra R k] (p : Spec (.of R) ⟶ X.left)
  (hp : (Spec.algebraMap R k ≫ p) (basePoint k) = v.val)

local notation "G" => Functor.obj (GroupScheme.baseChange p) K.toGrp
local notation "S" => Functor.obj (GroupScheme.baseChange (Spec.algebraMap R k)) G

local instance smoothDisc : Smooth (G).X.hom :=
  inferInstanceAs (Smooth (pullback.snd K.X.hom p))

local instance affineDisc : IsAffineHom (G).X.hom :=
  inferInstanceAs (IsAffineHom (pullback.snd K.X.hom p))

private def specialPoints :
    rationalPoints S ≃* (Over.mk (Spec.algebraMap R k ≫ p) ⟶ K.X) :=
  (baseChangeBasePointsEquiv (Spec.algebraMap R k) G).trans
    (baseChangePointsEquiv p K.toGrp (Over.mk (Spec.algebraMap R k)))

/-- Evaluate a point of the special fibre in the component group used to
label the exceptional fibre on the curve. -/
def specialLabel : rationalPoints S →* D.C v :=
  MonoidHom.mk' (fun a => D.label v ((specialPoints (K := K) p a).left (basePoint k))) (by
    intro a b
    rw [map_mul]
    exact D.label_mul v _ _ _ hp)

omit [IsAffineHom K.X.hom] in
theorem specialLabel_surjective : Function.Surjective (D.specialLabel v p hp) := by
  intro c
  obtain ⟨a, ha⟩ := D.exists_point_label v _ hp c
  obtain ⟨x, rfl⟩ := (specialPoints (K := K) p).surjective a
  exact ⟨x, ha⟩

theorem specialLabel_ker (h : NeutralInclusion i) :
    (D.specialLabel v p hp).ker = rationalIdentitySubgroup S := by
  let j := CommGroupScheme.groupHom i
  let j' := (GroupScheme.baseChange p).map j
  have hj := smoothBaseChange _ K.toGrp inferInstance J.toGrp j h.neutral _ p
  have hj' := smoothBaseChange _ G inferInstance _ j' hj _ (Spec.algebraMap R k)
  have he := (range_eq_connectedComponent hj').symm.trans
    (range_of_isPullback (overPullback_isPullback (Spec.algebraMap R k) j'.hom.hom))
  rw [show Set.range j'.hom.hom.left = _ from
    range_of_isPullback (overPullback_isPullback p j.hom.hom)] at he
  ext a
  rw [mem_rationalIdentitySubgroup_iff]
  change D.label v ((specialPoints (K := K) p a).left (basePoint k)) = 1 ↔
    _root_.ConnectedComponents.mk (a.left (basePoint k)) =
      _root_.ConnectedComponents.mk (identityPoint S)
  rw [_root_.ConnectedComponents.coe_eq_coe', he, Set.mem_preimage, Set.mem_preimage]
  let y := specialPoints (K := K) p a
  have hy : K.X.hom (y.left (basePoint k)) = v.val :=
    (over_apply _ _).trans hp
  have ey : y.left = (a.left ≫ pullback.fst (G).X.hom (Spec.algebraMap R k)) ≫
      pullback.fst K.X.hom p := by
    change (baseChangeBasePointsEquiv (Spec.algebraMap R k) G a).left ≫
      pullback.fst K.X.hom p = _
    rw [baseChangeBasePointsEquiv_left]
  change D.label v (y.left (basePoint k)) = 1 ↔
    ((a.left ≫ pullback.fst (G).X.hom (Spec.algebraMap R k)) ≫ pullback.fst K.X.hom p)
      (basePoint k) ∈ Set.range j.hom.hom.left
  rw [← ey, D.label_iff h]
  exact ⟨fun e w hw => (show v = w from Subtype.ext (hy.symm.trans hw)) ▸ e,
    fun e => e v hy⟩

/-- Identify the local component quotient with the label group of the
exceptional point. -/
def reductionLabel (h : NeutralInclusion i) : RationalComponentQuotient S ≃* D.C v := by
  let f := D.specialLabel v p hp
  have hf : f.ker = rationalIdentitySubgroup S := D.specialLabel_ker v p hp h
  let l := rationalComponentLift S f hf.ge
  refine MulEquiv.ofBijective l ⟨(injective_iff_map_eq_one l).mpr ?_, ?_⟩
  · intro x
    obtain ⟨a, rfl⟩ := rationalComponentProjection_surjective S x
    change a ∈ f.ker → a ∈ (rationalComponentProjection S).ker
    rw [hf, ker_rationalComponentProjection]
    exact id
  · intro c
    obtain ⟨a, ha⟩ := D.specialLabel_surjective v p hp c
    exact ⟨rationalComponentProjection S a, ha⟩

theorem reductionLabel_apply (h : NeutralInclusion i) (a : rationalPoints G) :
    D.reductionLabel v p hp h (reductionComponent k G a) =
      D.label v ((baseChangeBasePointsEquiv p K.toGrp a).left
        (Spec.algebraMap R k (basePoint k))) := by
  let b := Spec.algebraMap R k
  change D.label v ((specialPoints (K := K) p (baseChangeSectionHom b G a)).left
    (basePoint k)) = _
  have he : (specialPoints (K := K) p (baseChangeSectionHom b G a)).left =
      b ≫ (baseChangeBasePointsEquiv p K.toGrp a).left := by
    change (baseChangeBasePointsEquiv b G (baseChangeSectionHom b G a)).left ≫
      pullback.fst K.X.hom p = _
    rw [baseChangeBasePointsEquiv_left, baseChangeSectionHom_fst,
      baseChangeBasePointsEquiv_left, Category.assoc]
  rw [he]
  rfl

variable [IrreducibleSpace X.left] [NoetherianSpace X.left]

/-- An integral section gives a boundary modification with the label of
its reduction whenever the special point is the only point mapping into
the support. -/
theorem exists_reduction_modification (h : NeutralInclusion i)
    {U W : Over X.left} (r : W ⟶ U) (s : W ⟶ Over.mk p)
    (hu : ∀ x : U.left, U.hom x ≠ v.val)
    (hv : ∀ x, p x ∈ D.bad → x = Spec.algebraMap R k (basePoint k))
    (a : rationalPoints G) :
    ∃! g : W ⟶ J.X, g ≫ (CommGroupScheme.groupHom i).hom.hom =
        s ≫ baseChangeBasePointsEquiv p K.toGrp a ∧
      ∃ P : FppfTorsor J.toGrp, FppfTorsor.IsModification r s g P ∧
        picardClass X J P = D.localBoundary h v
          (Additive.ofMul (D.reductionLabel v p hp h (reductionComponent k G a))) := by
  apply D.exists_boundary_modification h v _ r s hu _ (baseChangeBasePointsEquiv p K.toGrp a)
  · intro x hx
    change p x = v.val at hx
    rw [hv x (hx.symm ▸ v.property), D.reductionLabel_apply]
  · intro x w hx
    change p x = w.val at hx
    rw [hv x (hx.symm ▸ w.property)] at hx
    exact Subtype.ext (hx.symm.trans hp)

end Langlands.Ngo.Hitchin.NeutralKernel.Support
