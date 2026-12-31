import Langlands.Ngo.Hitchin.BunDiagonal.ReadSections
import Mathlib.AlgebraicGeometry.Gluing

/-! # Gluing sections from coordinates -/

noncomputable section
universe u
open TensorProduct CategoryTheory AlgebraicGeometry Opposite CategoryTheory.Limits

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.Ngo.Hitchin.BunDiagonal.Grid

variable {k R C : Type u} [Field k] [CommRing R] [Algebra k R] [CommRing C] [Algebra k C]
  {X : Over (Spec (.of k))} {G : Grid X R} (H : Grid X C) (A : Charts X)
  {U V : X.left.Opens}

abbrev inc (hu : IsAffineOpen U) : Spec (SectionsOver H.g U) ⟶ H.Z := (hu.preimage H.g).fromSpec

abbrev resMap (h : V ≤ U) : Spec (SectionsOver H.g V) ⟶ Spec (SectionsOver H.g U) :=
  Spec.map (H.Z.presheaf.map (homOfLE (H.g.preimage_mono h)).op)

lemma resMap_inc (hu : IsAffineOpen U) (hv : IsAffineOpen V) (h : V ≤ U) :
    H.resMap h ≫ H.inc hu = H.inc hv :=
  (hu.preimage H.g).map_fromSpec (hv.preimage H.g) _

private def cover : H.Z.AffineOpenCover where
  I₀ := A.I
  X i := SectionsOver H.g (A.U i)
  f i := H.inc (A.affine i)
  idx x := (A.cover (H.g x)).choose
  covers x := by
    rw [inc, IsAffineOpen.range_fromSpec]
    exact (A.cover (H.g x)).choose_spec

variable {H}

private lemma joint {W : Scheme.{u}} (s t : H.Z ⟶ W)
    (h : ∀ i, H.inc (A.affine i) ≫ s = H.inc (A.affine i) ≫ t) : s = t :=
  (H.cover A).openCover.hom_ext _ _ h

private lemma agree {W : Scheme.{u}} (hu : IsAffineOpen U) (hv : IsAffineOpen V)
    (hw : IsAffineOpen (U ⊓ V)) (s : Spec (SectionsOver H.g U) ⟶ W)
    (t : Spec (SectionsOver H.g V) ⟶ W)
    (h : H.resMap (inf_le_left (b := V)) ≫ s = H.resMap (inf_le_right (a := U)) ≫ t) :
    pullback.fst (H.inc hu) (H.inc hv) ≫ s = pullback.snd _ _ ≫ t := by
  let f := pullback.fst (H.inc hu) (H.inc hv)
  let g := pullback.snd (H.inc hu) (H.inc hv)
  have e : f ≫ H.inc hu = g ≫ H.inc hv := pullback.condition
  have l : Set.range (f ≫ H.inc hu) ⊆ Set.range (H.inc hw) := by
    refine Set.Subset.trans ?_ ((hw.preimage H.g).range_fromSpec.symm.le)
    intro x hx
    have hl : x ∈ Set.range (H.inc hu) := by obtain ⟨y, rfl⟩ := hx; exact ⟨f y, rfl⟩
    have hr : x ∈ Set.range (H.inc hv) := by rw [e] at hx; obtain ⟨y, rfl⟩ := hx; exact ⟨g y, rfl⟩
    exact ⟨(hu.preimage H.g).range_fromSpec.le hl,
      (hv.preimage H.g).range_fromSpec.le hr⟩
  let d := IsOpenImmersion.lift _ _ l
  have df : d ≫ H.resMap (inf_le_left (b := V)) = f := by
    rw [← cancel_mono (H.inc hu), Category.assoc, H.resMap_inc hu hw]
    exact IsOpenImmersion.lift_fac _ _ l
  have dg : d ≫ H.resMap (inf_le_right (a := U)) = g := by
    rw [← cancel_mono (H.inc hv), Category.assoc, H.resMap_inc hv hw, ← e]
    exact IsOpenImmersion.lift_fac _ _ l
  change f ≫ s = g ≫ t
  rw [← df, ← dg, Category.assoc, Category.assoc, h]

variable {Y : Over G.Z} [IsAffineHom Y.hom] [LocallyOfFinitePresentation Y.hom]
  {c : R →ₐ[k] C} {s : H.Z ⟶ Y.left}

private abbrev targetInc (Y : Over G.Z) [IsAffineHom Y.hom] (hu : IsAffineOpen U) :
    Spec (SectionsOver (G.toX Y) U) ⟶ Y.left := ((hu.preimage G.g).preimage Y.hom).fromSpec

private abbrev decode (H : Grid X C) (hu : IsAffineOpen U) (p : (G.chart Y hu).Point c) :
    SectionsOver (G.toX Y) U ⟶ SectionsOver H.g U :=
  CommRingCat.ofHom ((H.equiv hu).toRingHom.comp p.val)

private abbrev localSection (H : Grid X C) (hu : IsAffineOpen U) (p : (G.chart Y hu).Point c) :
    Spec (SectionsOver H.g U) ⟶ Y.left := Spec.map (decode H hu p) ≫ targetInc Y hu

omit [LocallyOfFinitePresentation Y.hom] in
private lemma inc_comp (hu : IsAffineOpen U) (e : s ≫ G.toX Y = H.g) :
    H.inc hu ≫ s = Spec.map (s.appLE _ _ (pre_le e U)) ≫ targetInc Y hu :=
  (IsAffineOpen.SpecMap_appLE_fromSpec s ((hu.preimage G.g).preimage Y.hom)
    (hu.preimage H.g) (pre_le e U)).symm

omit [LocallyOfFinitePresentation Y.hom] in
lemma read_ext {t : H.Z ⟶ Y.left} (e : s ≫ G.toX Y = H.g) (d : t ≫ G.toX Y = H.g)
    (h : ∀ i b, read e (A.affine i) b = read d (A.affine i) b) : s = t := by
  apply joint A
  intro i
  rw [inc_comp _ e, inc_comp _ d]
  have he : s.appLE _ _ (pre_le e (A.U i)) = t.appLE _ _ (pre_le d (A.U i)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact ((read_apply e (A.affine i) x).symm.trans
      (congrArg (H.equiv (A.affine i)) (h i x))).trans (read_apply d (A.affine i) x)
  rw [he]

private lemma read_local (e : s ≫ G.toX Y = H.g) (hu : IsAffineOpen U)
    (p : (G.chart Y hu).Point c) (h : H.inc hu ≫ s = localSection H hu p)
    (b : SectionsOver (G.toX Y) U) : read e hu b = p.val b := by
  rw [inc_comp hu e, localSection, cancel_mono, Spec.map_inj] at h
  apply (H.equiv hu).injective
  rw [read_apply]
  exact congrArg (fun f => f b) h

private lemma local_res (hu : IsAffineOpen U) (hv : IsAffineOpen V) (h : V ≤ U)
    (p : (G.chart Y hu).Point c) :
    H.resMap h ≫ localSection H hu p = localSection H hv ((G.transition Y hu hv h).res p) := by
  let b := Y.left.presheaf.map (homOfLE ((G.toX Y).preimage_mono h)).op
  let q := (G.transition Y hu hv h).res p
  have hb : Spec.map b ≫ targetInc Y hu = targetInc Y hv :=
    (hu.preimage (G.toX Y)).map_fromSpec (hv.preimage (G.toX Y)) _
  have he : decode H hu p ≫ H.Z.presheaf.map (homOfLE (H.g.preimage_mono h)).op =
      b ≫ decode H hv q := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact (H.equiv_res hu hv h (p.val x)).trans (congrArg (H.equiv hv)
      ((G.transition Y hu hv h).res_apply p x).symm)
  rw [resMap, localSection, localSection, ← Spec.map_comp_assoc, he, Spec.map_comp,
    Category.assoc, hb]

namespace Change
variable (a : Change H G c)

private lemma local_over (hu : IsAffineOpen U) (p : (G.chart Y hu).Point c) :
    localSection H hu p ≫ Y.hom = H.inc hu ≫ a.u := by
  have hd : Y.hom.app (G.g ⁻¹ᵁ U) ≫ decode H hu p = a.u.appLE _ _ (pre_le a.eg U) := by
    rw [← cancel_epi (G.iso hu).hom]
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    exact (congrArg (H.equiv hu) (p.over x)).trans
      (G.equiv_push H hu c a.eg a.ef a.ev x).symm
  have ht : targetInc Y hu ≫ Y.hom = Spec.map (Y.hom.app (G.g ⁻¹ᵁ U)) ≫ G.inc hu := by
    have h := IsAffineOpen.SpecMap_appLE_fromSpec Y.hom (hu.preimage G.g)
      ((hu.preimage G.g).preimage Y.hom) le_rfl
    rw [Scheme.Hom.appLE_eq_app] at h
    exact h.symm
  rw [localSection, Category.assoc, ht, ← Spec.map_comp_assoc, hd]
  exact IsAffineOpen.SpecMap_appLE_fromSpec _ (hu.preimage G.g) (hu.preimage H.g) _

include a in
theorem glue [X.left.IsSeparated] (p : ∀ i, (G.charts Y A i).Point c)
    (h : (G.overlaps Y A).Matches p) :
    ∃ (s : H.Z ⟶ Y.left) (hs : s ≫ Y.hom = a.u),
      ∀ i b, read (a.toX_eq hs) (A.affine i) b = (p i).val b := by
  let F : ∀ i, (H.cover A).openCover.X i ⟶ Y.left := fun i => localSection H (A.affine i) (p i)
  have e : ∀ i j, pullback.fst ((H.cover A).openCover.f i) ((H.cover A).openCover.f j) ≫ F i =
      pullback.snd _ _ ≫ F j := by
    intro i j
    let hw := (A.affine i).inf (A.affine j)
    refine agree (H := H) (A.affine i) (A.affine j) hw (localSection H (A.affine i) (p i))
      (localSection H (A.affine j) (p j)) ?_
    rw [local_res (A.affine i) hw, local_res (A.affine j) hw]
    have eq : (((G.overlaps Y A).left i j).res (p i)).val =
        (((G.overlaps Y A).right i j).res (p j)).val := RingHom.ext (h i j)
    exact congrArg (fun r => Spec.map (CommRingCat.ofHom ((H.equiv hw).toRingHom.comp r)) ≫
      targetInc Y hw) eq
  let s := (H.cover A).openCover.glueMorphisms F e
  have hs (i : A.I) : H.inc (A.affine i) ≫ s = localSection H (A.affine i) (p i) :=
    (H.cover A).openCover.ι_glueMorphisms F e i
  have es : s ≫ Y.hom = a.u := joint A _ _ fun i => by
    rw [← Category.assoc, hs, a.local_over]
  exact ⟨s, es, fun i => read_local (a.toX_eq es) (A.affine i) (p i) (hs i)⟩

end Change
end Langlands.Ngo.Hitchin.BunDiagonal.Grid
