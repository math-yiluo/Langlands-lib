import Langlands.Ngo.Hitchin.NeutralBoundary
import Langlands.Ngo.Hitchin.PicardPointComponents
import Langlands.GroupScheme.TorsorModification

/-! # Boundary torsors as modifications of the trivial torsor -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.FiniteEtaleImage
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical

namespace Langlands.Ngo.Hitchin.NeutralKernel.Support

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {k : Type u} [Field k] [IsAlgClosed k]
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom]
  {J K : CommGroupScheme X.left} {i : J ⟶ K} [IsAffineHom K.X.hom] [Smooth K.X.hom]
  (D : Support (X := X) K) (h : NeutralInclusion i)
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

/-- The reduction with the given fibre labels, regarded directly as an open
subscheme of the full group over the curve. -/
structure LabelledReduction (i : J ⟶ K) (d : D.M) where
  P : FppfTorsor J.toGrp
  f : Along (CommGroupScheme.groupHom i) P (trivial K.toGrp)
  op : IsOpenImmersion f.hom.left
  image : ∀ z : K.X.left, z ∈ Set.range f.hom.left ↔
    ∀ v : D.bad, K.X.hom z = v.val → D.label v z = d v

private def specialize (R : picardKernelFiber X i pt) :
    Along (CommGroupScheme.groupHom i) ((picardFiber X J (𝟙 pt)).obj (torsor R))
      (trivial K.toGrp) := by
  let b := (family X pt).hom
  let a : Along ((baseChange b).map (CommGroupScheme.groupHom i))
      (torsor R) ((trivial K.toGrp).pullback b) := by
    refine ⟨arrow R, ?_⟩
    intro W g p
    exact (equiv R g p).trans (translate g (p ≫ arrow R))
  let m := picardFiberAlong X i (𝟙 pt) a
  let e := constantPicardFiber X K (𝟙 pt) (trivial K.toGrp)
  refine ⟨m.hom ≫ e.iso.hom, ?_⟩
  intro W g p
  rw [← Category.assoc, m.equivariant, e.equivariant, Category.assoc]

omit [IsAlgClosed k] [LocallyOfFiniteType X.hom] [IsAffineHom K.X.hom] in
private theorem specialize_left (R : picardKernelFiber X i pt) :
    (specialize R).hom.left = pullback.fst (torsor R).X.hom (parameterFiber X (𝟙 pt)).left ≫
      (arrow R).left ≫ proj (X := X) K pt := by
  let f := parameterFiber X (𝟙 pt)
  let b := (family X pt).hom
  let P := trivial K.toGrp
  have e : (constantPicardFiber X K (𝟙 pt) P).iso.hom.left =
      pullback.fst (P.pullback b).X.hom f.left ≫ pullback.fst P.X.hom b := by
    change (P.pullbackComparison b f.left (𝟙 X.left) (Over.w f)).iso.hom.left ≫
      P.pullbackId.iso.hom.left = _
    rw [pullbackId_hom_left, pullbackComparison_hom_fst]
  change ((Over.pullback f.left).map (arrow R)).left ≫
    (constantPicardFiber X K (𝟙 pt) P).iso.hom.left = _
  rw [e]
  exact pullback.lift_fst_assoc ..

section

variable {D} {d : D.M} (L : D.LabelledReduction i d)
omit [IsAffineHom K.X.hom]

lemma LabelledReduction.lift {W : Over X.left} (z : W ⟶ K.X)
    (hz : ∀ (x : W.left) (v : D.bad), W.hom x = v.val → D.label v (z.left x) = d v) :
    ∃ s : W ⟶ L.P.X, s ≫ L.f.hom = z := by
  have := L.op
  have hr : Set.range z.left ⊆ Set.range L.f.hom.left := by
    rintro _ ⟨x, rfl⟩
    exact (L.image _).mpr fun v hv => hz x v ((over_apply z x).symm.trans hv)
  exact ⟨liftOver L.f.hom z hr, liftOver_fac _ _ _⟩

/-- Sections of the ambient group with the prescribed labels give frames
of the reduction. Their ratio computes the transition on any overlap. -/
lemma LabelledReduction.modification {U V W : Over X.left} (r : W ⟶ U) (s : W ⟶ V)
    (a : U ⟶ K.X) (b : V ⟶ K.X) (g : W ⟶ J.X)
    (ha : ∀ (x : U.left) (v : D.bad), U.hom x = v.val → D.label v (a.left x) = d v)
    (hb : ∀ (x : V.left) (v : D.bad), V.hom x = v.val → D.label v (b.left x) = d v)
    (he : s ≫ b = (g ≫ (CommGroupScheme.groupHom i).hom.hom) * (r ≫ a)) :
    IsModification r s g L.P := by
  obtain ⟨p, hp⟩ := L.lift a ha
  obtain ⟨q, hq⟩ := L.lift b hb
  have := L.op
  have : Mono L.f.hom := Over.mono_of_mono_left _
  refine ⟨p, q, (cancel_mono L.f.hom).mp ?_⟩
  rw [Category.assoc, hq, L.f.equivariant, Category.assoc, hp]
  exact he

end

include D h in
omit [IsAffineHom K.X.hom] in
/-- A transition on the complement of the support has a unique neutral lift. -/
theorem lift_off_support {W : Over X.left} (hw : ∀ x : W.left, W.hom x ∉ D.bad)
    (z : W ⟶ K.X) :
    ∃! g : W ⟶ J.X, g ≫ (CommGroupScheme.groupHom i).hom.hom = z := by
  let j := (CommGroupScheme.groupHom i).hom.hom
  have : IsOpenImmersion j.left := h.neutral.isOpenImmersion
  have : Mono j := Over.mono_of_mono_left _
  have hr : Set.range z.left ⊆ Set.range j.left := by
    rintro _ ⟨x, rfl⟩
    apply (D.label_iff h _).mpr
    intro v hv
    exact (hw x (((over_apply z x).symm.trans hv).symm ▸ v.property)).elim
  exact ⟨liftOver j z hr, liftOver_fac _ _ _, fun _ he =>
    (cancel_mono j).mp (he.trans (liftOver_fac j z hr).symm)⟩

variable [IrreducibleSpace X.left] [NoetherianSpace X.left]

theorem exists_labelledReduction (d : D.M) :
    ∃ L : D.LabelledReduction i d, picardClass X J L.P = D.tupleBoundary h (Additive.ofMul d) := by
  let _ := kernelAction X i
  let _ := TwistBaseChange.action (family X pt).hom J.toGrp K.X
  let a := LocallyConstant.const (pt).left d
  obtain ⟨R, ho, hr⟩ := D.model h a
  let b := (family X pt).hom
  let f := parameterFiber X (𝟙 pt)
  have : IsIso f.left := inferInstanceAs (IsIso (parameterFiberIso X).hom.left)
  have : IsIso b := inferInstanceAs (IsIso (parameterFiberIso X).inv.left)
  have : IsIso (proj (X := X) K pt) := inferInstanceAs (IsIso (pullback.fst K.X.hom b))
  have : IsOpenImmersion (arrow R).left := ho
  have op : IsOpenImmersion (specialize R).hom.left := by
    rw [specialize_left]
    infer_instance
  refine ⟨⟨_, specialize R, op, ?_⟩, ?_⟩
  · intro z
    rw [specialize_left]
    let l := pullback.fst (torsor R).X.hom f.left
    let p := proj (X := X) K pt
    constructor
    · rintro ⟨y, rfl⟩
      exact hr.subset (Set.mem_range_self (f := (arrow R).left) (l y))
    · intro hz
      obtain ⟨w, rfl⟩ := p.surjective z
      obtain ⟨y, rfl⟩ := hr.symm.subset (show w ∈ D.locus a from hz)
      obtain ⟨x, rfl⟩ := l.surjective y
      exact ⟨x, rfl⟩
  · have hc := D.code_eq h R (d := a) hr.subset
    have he := D.tupleBoundary_code h R
    rw [hc] at he
    exact he.symm

/-- If a section on the local piece has label `c` at the exceptional
point, a lift of its restriction to the neutral group gives a modification
whose class is the individual boundary. -/
theorem localBoundary_modification (v : D.bad) (c : D.C v)
    {U V W : Over X.left} (r : W ⟶ U) (s : W ⟶ V)
    (hu : ∀ x : U.left, U.hom x ≠ v.val)
    (hv : ∀ (x : V.left) (w : D.bad), V.hom x = w.val → w = v)
    (z : V ⟶ K.X) (hz : ∀ x : V.left, V.hom x = v.val → D.label v (z.left x) = c)
    (g : W ⟶ J.X) (hg : g ≫ (CommGroupScheme.groupHom i).hom.hom = s ≫ z) :
    ∃ P : FppfTorsor J.toGrp, IsModification r s g P ∧
      picardClass X J P = D.localBoundary h v (Additive.ofMul c) := by
  obtain ⟨L, he⟩ := D.exists_labelledReduction h (Pi.mulSingle v c)
  refine ⟨L.P, L.modification r s 1 z g ?_ ?_ ?_, he⟩
  · intro x w hw
    have hne : w ≠ v := by rintro rfl; exact hu x hw
    rw [Pi.mulSingle_eq_of_ne hne]
    have h1 : (1 : U ⟶ K.X).left x ∈ Set.range (CommGroupScheme.groupHom i).hom.hom.left := by
      refine ⟨(1 : U ⟶ J.X).left x, ?_⟩
      exact congrArg (fun f : U ⟶ K.X => f.left x)
        (MonObj.one_comp (CommGroupScheme.groupHom i).hom.hom)
    exact (D.label_iff h _).mp h1 w ((over_apply _ x).trans hw)
  · intro x w hw
    obtain rfl := hv x w hw
    rw [Pi.mulSingle_eq_same]
    exact hz x hw
  · rw [hg, MonObj.comp_one, mul_one]

theorem exists_boundary_modification (v : D.bad) (c : D.C v)
    {U V W : Over X.left} (r : W ⟶ U) (s : W ⟶ V)
    (hu : ∀ x : U.left, U.hom x ≠ v.val)
    (hv : ∀ (x : V.left) (w : D.bad), V.hom x = w.val → w = v)
    (z : V ⟶ K.X) (hz : ∀ x : V.left, V.hom x = v.val → D.label v (z.left x) = c) :
    ∃! g : W ⟶ J.X, g ≫ (CommGroupScheme.groupHom i).hom.hom = s ≫ z ∧
      ∃ P : FppfTorsor J.toGrp, IsModification r s g P ∧
        picardClass X J P = D.localBoundary h v (Additive.ofMul c) := by
  have hw (x : W.left) : W.hom x ∉ D.bad := by
    intro hx
    have he := hv (s.left x) ⟨W.hom x, hx⟩ (over_apply s x)
    exact hu (r.left x) ((over_apply r x).trans (congrArg Subtype.val he))
  obtain ⟨g, hg, unique⟩ := D.lift_off_support h hw (s ≫ z)
  exact ⟨g, ⟨hg, D.localBoundary_modification h v c r s hu hv z hz g hg⟩,
    fun y hy => unique y hy.1⟩

end Langlands.Ngo.Hitchin.NeutralKernel.Support
