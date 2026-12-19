import Langlands.Ngo.Hitchin.GmFrameTorsor

/-! # The frame functor is fully faithful -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.Picard
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.GmFrame

section Generic

variable {C : Type*} [Category* C] {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat}

set_option backward.isDefEq.respectTransparency false in
/-- Restricting the section of an arrow on the identity slice is its pullback. -/
lemma presheafHom_identity_restrict {T U : C} {L M : F.obj (.mk (op T))} (a : U ⟶ T)
    (φ : L ⟶ M) :
    (F.presheafHom L M).map (Over.homMk a (by simp) : Over.mk a ⟶ Over.mk (𝟙 T)).op
      (F.presheafHomObjHomEquiv φ) = (F.map a.op.toLoc).toFunctor.map φ := by
  change pullHom (F := F) (F.presheafHomObjHomEquiv φ) a a a = _
  simp [Pseudofunctor.presheafHomObjHomEquiv, pullHom,
    Pseudofunctor.mapComp'_id_comp_hom_app,
    Pseudofunctor.mapComp'_id_comp_inv_app, ← Functor.map_comp,
    ← reassoc_of% Cat.Hom₂.comp_app, ← Cat.Hom₂.comp_app]

/-- The canonical gluing arrow between two pullbacks of a pulled-back object. -/
abbrev canonicalHom ⦃X S : C⦄ (p : X ⟶ S) (M : F.obj (.mk (op S))) ⦃Y' : C⦄ (q : Y' ⟶ S)
    (f₁ f₂ : Y' ⟶ X) (h₁ : f₁ ≫ p = q) (h₂ : f₂ ≫ p = q) :
    (F.map f₁.op.toLoc).toFunctor.obj ((F.map p.op.toLoc).toFunctor.obj M) ⟶
      (F.map f₂.op.toLoc).toFunctor.obj ((F.map p.op.toLoc).toFunctor.obj M) :=
  (Pseudofunctor.DescentData.ofObj (F := F) (f := fun _ : Unit => p) M).hom q
    (i₁ := ()) (i₂ := ()) f₁ f₂ h₁ h₂

lemma canonicalHom_self ⦃X S : C⦄ (p : X ⟶ S) (M : F.obj (.mk (op S))) ⦃Y' : C⦄
    (q : Y' ⟶ S) (f : Y' ⟶ X) (h : f ≫ p = q) : canonicalHom p M q f f h h = 𝟙 _ :=
  (Pseudofunctor.DescentData.ofObj (F := F) (f := fun _ : Unit => p) M).hom_self q
    (i := ()) f h

lemma canonicalHom_comp ⦃X S : C⦄ (p : X ⟶ S) (M : F.obj (.mk (op S))) ⦃Y' : C⦄
    (q : Y' ⟶ S) (f₁ f₂ f₃ : Y' ⟶ X) (h₁ : f₁ ≫ p = q) (h₂ : f₂ ≫ p = q) (h₃ : f₃ ≫ p = q) :
    canonicalHom p M q f₁ f₂ h₁ h₂ ≫ canonicalHom p M q f₂ f₃ h₂ h₃ =
      canonicalHom p M q f₁ f₃ h₁ h₃ :=
  (Pseudofunctor.DescentData.ofObj (F := F) (f := fun _ : Unit => p) M).hom_comp q
    (i₁ := ()) (i₂ := ()) (i₃ := ()) f₁ f₂ f₃ h₁ h₂ h₃

lemma canonicalHom_pullHom ⦃X S : C⦄ (p : X ⟶ S) (M : F.obj (.mk (op S))) ⦃Y'' Y' : C⦄
    (g : Y'' ⟶ Y') (q : Y' ⟶ S) (q' : Y'' ⟶ S) (hq : g ≫ q = q') (f₁ f₂ : Y' ⟶ X)
    (h₁ : f₁ ≫ p = q) (h₂ : f₂ ≫ p = q) (gf₁ gf₂ : Y'' ⟶ X) (hg₁ : g ≫ f₁ = gf₁)
    (hg₂ : g ≫ f₂ = gf₂) (h₁' : gf₁ ≫ p = q') (h₂' : gf₂ ≫ p = q') :
    pullHom (F := F) (canonicalHom p M q f₁ f₂ h₁ h₂) g gf₁ gf₂ hg₁ hg₂ =
      canonicalHom p M q' gf₁ gf₂ h₁' h₂' :=
  (Pseudofunctor.DescentData.ofObj (F := F) (f := fun _ : Unit => p) M).pullHom_hom g q q' hq
    (i₁ := ()) (i₂ := ()) f₁ f₂ h₁ h₂ gf₁ gf₂ hg₁ hg₂

set_option backward.isDefEq.respectTransparency false in
/-- A morphism of descent data from a twisted pulled-back object to a pulled-back object
satisfies a twisted compatibility of restrictions. -/
lemma pullHom_eq_of_comm ⦃X S : C⦄ (p : X ⟶ S) ⦃M N : F.obj (.mk (op S))⦄
    (e : (F.map p.op.toLoc).toFunctor.obj M ⟶ (F.map p.op.toLoc).toFunctor.obj N)
    ⦃Y' : C⦄ (q : Y' ⟶ S) (f₁ f₂ : Y' ⟶ X) (h₁ : f₁ ≫ p = q) (h₂ : f₂ ≫ p = q)
    (u : (F.map f₂.op.toLoc).toFunctor.obj ((F.map p.op.toLoc).toFunctor.obj M) ⟶
      (F.map f₂.op.toLoc).toFunctor.obj ((F.map p.op.toLoc).toFunctor.obj M))
    (w : (F.map q.op.toLoc).toFunctor.obj M ⟶ (F.map q.op.toLoc).toFunctor.obj M)
    (hw : w ≫ (F.mapComp' p.op.toLoc f₂.op.toLoc q.op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, h₂])).hom.toNatTrans.app M =
      (F.mapComp' p.op.toLoc f₂.op.toLoc q.op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, h₂])).hom.toNatTrans.app M ≫ u)
    (comm : (F.map f₁.op.toLoc).toFunctor.map e ≫ canonicalHom p N q f₁ f₂ h₁ h₂ =
      (canonicalHom p M q f₁ f₂ h₁ h₂ ≫ u) ≫ (F.map f₂.op.toLoc).toFunctor.map e) :
    pullHom e f₁ q q h₁ h₁ = w ≫ pullHom e f₂ q q h₂ h₂ := by
  simp only [canonicalHom, Pseudofunctor.DescentData.ofObj_hom] at comm
  have key := congrArg (· ≫ (F.mapComp' p.op.toLoc f₂.op.toLoc q.op.toLoc
    (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, h₂])).inv.toNatTrans.app N) comm
  simp only [Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app, Category.comp_id] at key
  simp only [pullHom]
  rw [key, reassoc_of% hw]
  simp only [Cat.Hom.hom_inv_id_toNatTrans_app_assoc]

section Twisted

variable {X S : C} (p : X ⟶ S) (M : F.obj (.mk (op S)))
  (u : ∀ ⦃Y' : C⦄ (q : Y' ⟶ S) (f₁ f₂ : Y' ⟶ X), f₁ ≫ p = q → f₂ ≫ p = q →
    ((F.map f₂.op.toLoc).toFunctor.obj ((F.map p.op.toLoc).toFunctor.obj M) ⟶
      (F.map f₂.op.toLoc).toFunctor.obj ((F.map p.op.toLoc).toFunctor.obj M)))
  (u_pullHom : ∀ ⦃Y'' Y' : C⦄ (g : Y'' ⟶ Y') (q : Y' ⟶ S) (q' : Y'' ⟶ S), g ≫ q = q' →
    ∀ (f₁ f₂ : Y' ⟶ X) (h₁ : f₁ ≫ p = q) (h₂ : f₂ ≫ p = q) (gf₁ gf₂ : Y'' ⟶ X),
    g ≫ f₁ = gf₁ → ∀ (hg₂ : g ≫ f₂ = gf₂) (h₁' : gf₁ ≫ p = q') (h₂' : gf₂ ≫ p = q'),
    pullHom (F := F) (u q f₁ f₂ h₁ h₂) g gf₂ gf₂ hg₂ hg₂ = u q' gf₁ gf₂ h₁' h₂')
  (u_self : ∀ ⦃Y' : C⦄ (q : Y' ⟶ S) (f : Y' ⟶ X) (h : f ≫ p = q), u q f f h h = 𝟙 _)
  (u_comp : ∀ ⦃Y' : C⦄ (q : Y' ⟶ S) (f₁ f₂ f₃ : Y' ⟶ X) (h₁ : f₁ ≫ p = q)
    (h₂ : f₂ ≫ p = q) (h₃ : f₃ ≫ p = q),
    u q f₁ f₂ h₁ h₂ ≫ canonicalHom p M q f₂ f₃ h₂ h₃ ≫ u q f₂ f₃ h₂ h₃ =
      canonicalHom p M q f₂ f₃ h₂ h₃ ≫ u q f₁ f₃ h₁ h₃)

/-- A pulled-back object whose canonical gluing arrows are twisted by automorphisms. -/
def twistedDescentData : F.DescentData (fun _ : Unit => p) where
  obj _ := (F.map p.op.toLoc).toFunctor.obj M
  hom _ q _ _ f₁ f₂ h₁ h₂ := canonicalHom p M q f₁ f₂ h₁ h₂ ≫ u q f₁ f₂ h₁ h₂
  pullHom_hom _ _ g q q' hq _ _ f₁ f₂ h₁ h₂ gf₁ gf₂ hg₁ hg₂ := by
    have h₁' : gf₁ ≫ p = q' := by rw [← hg₁, Category.assoc, h₁, hq]
    have h₂' : gf₂ ≫ p = q' := by rw [← hg₂, Category.assoc, h₂, hq]
    rw [pullHom_comp (F := F) (M₃ := (F.map p.op.toLoc).toFunctor.obj M) (f₃ := f₂) _ _ g
      gf₁ gf₂ gf₂ hg₁ hg₂ hg₂,
      canonicalHom_pullHom p M g q q' hq f₁ f₂ h₁ h₂ gf₁ gf₂ hg₁ hg₂ h₁' h₂',
      u_pullHom g q q' hq f₁ f₂ h₁ h₂ gf₁ gf₂ hg₁ hg₂ h₁' h₂']
  hom_self _ q _ f h := by
    rw [canonicalHom_self, u_self, Category.comp_id]
  hom_comp _ q _ _ _ f₁ f₂ f₃ h₁ h₂ h₃ := by
    rw [Category.assoc, u_comp q f₁ f₂ f₃ h₁ h₂ h₃, ← Category.assoc,
      canonicalHom_comp p M q f₁ f₂ f₃ h₁ h₂ h₃]

/-- The restrictions of the arrow out of a twisted pulled-back object given by a descent
isomorphism differ by the twist. -/
lemma twisted_pullHom_eq (N : F.obj (.mk (op S)))
    (α : (F.toDescentData (fun _ : Unit => p)).obj N ≅
      twistedDescentData p M u u_pullHom u_self u_comp)
    ⦃Y' : C⦄ (q : Y' ⟶ S) (f₁ f₂ : Y' ⟶ X) (h₁ : f₁ ≫ p = q) (h₂ : f₂ ≫ p = q)
    (w : (F.map q.op.toLoc).toFunctor.obj M ⟶ (F.map q.op.toLoc).toFunctor.obj M)
    (hw : w ≫ (F.mapComp' p.op.toLoc f₂.op.toLoc q.op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, h₂])).hom.toNatTrans.app M =
      (F.mapComp' p.op.toLoc f₂.op.toLoc q.op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, h₂])).hom.toNatTrans.app M ≫
          u q f₁ f₂ h₁ h₂) :
    pullHom (F := F) (α.inv.hom () : (F.map p.op.toLoc).toFunctor.obj M ⟶
        (F.map p.op.toLoc).toFunctor.obj N) f₁ q q h₁ h₁ =
      w ≫ pullHom (F := F) (α.inv.hom () : (F.map p.op.toLoc).toFunctor.obj M ⟶
        (F.map p.op.toLoc).toFunctor.obj N) f₂ q q h₂ h₂ :=
  pullHom_eq_of_comm p (α.inv.hom ()) q f₁ f₂ h₁ h₂ (u q f₁ f₂ h₁ h₂) w hw
    (α.inv.comm q f₁ f₂ h₁ h₂)

end Twisted

end Generic

section Descent

variable {Y X : Scheme.{u}}

lemma ofArrows_mem_fpqc (p : X ⟶ Y) [Flat p] [Surjective p] [LocallyOfFinitePresentation p] :
    Sieve.ofArrows (fun _ : Unit => X) (fun _ => p) ∈ Scheme.fpqcTopology Y := by
  have h := Precoverage.generate_mem_toGrothendieck
    (Scheme.fppfPrecoverage_le_fpqcPrecoverage _ (Scheme.Hom.singleton_mem_fppfPrecoverage p))
  rwa [← Presieve.ofArrows_pUnit] at h

lemma isSheafFor_presheafHom (p : X ⟶ Y) [Flat p] [Surjective p] [LocallyOfFinitePresentation p]
    (L M : PicardGroupoid Y) :
    Presieve.IsSheafFor (PicardGroupoid.pseudofunctor.presheafHom L M)
      (Presieve.singleton (Over.homMk p : Over.mk p ⟶ Over.mk (𝟙 Y))) := by
  have h := (Pseudofunctor.bijective_toDescentData_map_iff (F := PicardGroupoid.pseudofunctor)
    (f := fun _ : Unit => p) L M).1
    ((PicardGroupoid.pseudofunctor.fullyFaithfulToDescentData _ (ofArrows_mem_fpqc p)).map_bijective
      L M)
  have e : (Presieve.ofArrows (fun _ : Unit => Over.mk p)
      fun _ => (Over.homMk p : Over.mk p ⟶ Over.mk (𝟙 Y))) =
        Presieve.singleton (Over.homMk p : Over.mk p ⟶ Over.mk (𝟙 Y)) :=
    Presieve.ofArrows_pUnit _
  rw [← e]
  exact h

lemma pullback_map_injective (p : X ⟶ Y) [Flat p] [Surjective p] [LocallyOfFinitePresentation p]
    {L M : PicardGroupoid Y} {v w : L ⟶ M}
    (h : (PicardGroupoid.pullback p).map v = (PicardGroupoid.pullback p).map w) : v = w :=
  PicardGroupoid.pseudofunctor.presheafHomObjHomEquiv.injective <|
    Presieve.isSeparatedFor_singleton.1 (isSheafFor_presheafHom p L M).isSeparatedFor <|
      (presheafHom_identity_restrict (F := PicardGroupoid.pseudofunctor) p v).trans
        (h.trans (presheafHom_identity_restrict (F := PicardGroupoid.pseudofunctor) p w).symm)

lemma exists_pullback_map_eq (p : X ⟶ Y) [Flat p] [Surjective p] [LocallyOfFinitePresentation p]
    {L M : PicardGroupoid Y}
    (d : (PicardGroupoid.pullback p).obj L ⟶ (PicardGroupoid.pullback p).obj M)
    (hd : ∀ (Z : Over Y) (q₁ q₂ : Z ⟶ Over.mk p),
      (PicardGroupoid.pseudofunctor.presheafHom L M).map q₁.op d =
        (PicardGroupoid.pseudofunctor.presheafHom L M).map q₂.op d) :
    ∃ v : L ⟶ M, (PicardGroupoid.pullback p).map v = d := by
  obtain ⟨y, hy, -⟩ := Presieve.isSheafFor_singleton.1 (isSheafFor_presheafHom p L M) d
    (fun q₁ q₂ _ => hd _ q₁ q₂)
  refine ⟨PicardGroupoid.pseudofunctor.presheafHomObjHomEquiv.symm y, ?_⟩
  refine (presheafHom_identity_restrict (F := PicardGroupoid.pseudofunctor) p _).symm.trans ?_
  rw [Equiv.apply_symm_apply]
  exact hy

end Descent


section Units

variable {Z : Scheme.{u}}

/-- Scalar automorphisms commute with every arrow of line bundles on the same scheme. -/
@[reassoc]
lemma unitHomEquiv_comm {L M : LineBundle Z} (φ : Core.mk L ⟶ Core.mk M) (r : Γ(Z, ⊤)ˣ) :
    PicardGroupoid.unitHomEquiv L r ≫ φ = φ ≫ PicardGroupoid.unitHomEquiv M r := by
  apply Core.hom_ext
  have h := congrArg (fun a : Aut M => a.asIso.hom) (LineBundle.unitAutEquiv_conjugate φ.iso r)
  change (LineBundle.unitAutEquiv L r).asIso.hom ≫ φ.iso.hom =
    φ.iso.hom ≫ (LineBundle.unitAutEquiv M r).asIso.hom
  rw [← h]
  simp [Aut.autMulEquivOfIso]

end Units

section Torsor

variable {S : Scheme.{u}} {G : GroupScheme S} {Xo : Over S} [ModObj G.X Xo]

lemma torsorDiff_comp (hX : IsIso (ModObj.leftSMul G.X Xo)) {Z W : Over S} (t : W ⟶ Z)
    (x y : Z ⟶ Xo) : torsorDiff hX (t ≫ x) (t ≫ y) = t ≫ torsorDiff hX x y :=
  (eq_torsorDiff hX ((ModObj.comp_smul t _ x).symm.trans
    (congrArg (t ≫ ·) (torsorDiff_smul hX x y)))).symm

lemma torsorDiff_self (hX : IsIso (ModObj.leftSMul G.X Xo)) {Z : Over S} (x : Z ⟶ Xo) :
    torsorDiff hX x x = 1 :=
  (eq_torsorDiff hX (one_smul _ x)).symm

lemma torsorDiff_mul (hX : IsIso (ModObj.leftSMul G.X Xo)) {Z : Over S} (x y z : Z ⟶ Xo) :
    torsorDiff hX y x * torsorDiff hX z y = torsorDiff hX z x :=
  eq_torsorDiff hX ((mul_smul _ _ z).trans ((congrArg _ (torsorDiff_smul hX z y)).trans
    (torsorDiff_smul hX y x)))

end Torsor

section Frames

variable {Y : Scheme.{u}}

/-- The frame of the identity point of the frame torsor. -/
abbrev tautFrame (L : PicardGroupoid Y) :
    (PicardGroupoid.pullback (frameTorsor L).X.hom).obj (Core.mk (LineBundle.trivial Y)) ⟶
      (PicardGroupoid.pullback (frameTorsor L).X.hom).obj L :=
  frameEquiv L (frameTorsor L).X (𝟙 _)

lemma frameEquiv_map_id {L M : PicardGroupoid Y} (v : L ⟶ M) :
    frameEquiv M (frameTorsor L).X ((frameFunctor Y).map v).iso.hom =
      tautFrame L ≫ (PicardGroupoid.pullback (frameTorsor L).X.hom).map v :=
  (congrArg (frameEquiv M _) (Category.id_comp _).symm).trans (frameEquiv_map v _ (𝟙 _))

instance faithful : (frameFunctor Y).Faithful where
  map_injective {L M} v w h := pullback_map_injective (frameTorsor L).X.hom <|
    (cancel_epi (tautFrame L)).1 <| (frameEquiv_map_id v).symm.trans <|
      (congrArg (fun a => frameEquiv M _ a.iso.hom) h).trans (frameEquiv_map_id w)

/-- The arrow of pulled-back line bundles over the frame torsor given by an arrow of
frame torsors. -/
abbrev torsorArrow {L M : PicardGroupoid Y} (φ : frameTorsor L ⟶ frameTorsor M) :
    (PicardGroupoid.pullback (frameTorsor L).X.hom).obj L ⟶
      (PicardGroupoid.pullback (frameTorsor L).X.hom).obj M :=
  Groupoid.inv (tautFrame L) ≫ frameEquiv M _ (𝟙 _ ≫ φ.iso.hom)

lemma tautFrame_torsorArrow {L M : PicardGroupoid Y} (φ : frameTorsor L ⟶ frameTorsor M) :
    tautFrame L ≫ torsorArrow φ = frameEquiv M _ (𝟙 _ ≫ φ.iso.hom) := by
  rw [torsorArrow, ← Category.assoc, Groupoid.comp_inv, Category.id_comp]

lemma frameEquiv_restrict_torsorArrow {L M : PicardGroupoid Y}
    (φ : frameTorsor L ⟶ frameTorsor M) {Z : Over Y} (q : Z ⟶ (frameTorsor L).X) :
    frameEquiv L Z q ≫ (PicardGroupoid.pseudofunctor.presheafHom L M).map q.op (torsorArrow φ) =
      frameEquiv M Z (q ≫ φ.iso.hom) := by
  have h1 : frameEquiv L Z q = pullHom (F := PicardGroupoid.pseudofunctor) (tautFrame L) q.left
      Z.hom Z.hom (Over.w q) (Over.w q) :=
    (congrArg (frameEquiv L Z) (Category.comp_id q).symm).trans (frameEquiv_comp L q (𝟙 _))
  have h2 : frameEquiv M Z (q ≫ φ.iso.hom) = pullHom (F := PicardGroupoid.pseudofunctor)
      (frameEquiv M _ (𝟙 _ ≫ φ.iso.hom)) q.left Z.hom Z.hom (Over.w q) (Over.w q) :=
    (congrArg (frameEquiv M Z) (congrArg (q ≫ ·) (Category.id_comp _).symm)).trans
      (frameEquiv_comp M q _)
  rw [h1, h2]
  refine (pullHom_comp (F := PicardGroupoid.pseudofunctor) (tautFrame L) (torsorArrow φ) q.left
    Z.hom Z.hom Z.hom (Over.w q) (Over.w q) (Over.w q)).symm.trans ?_
  exact congrArg (fun k => pullHom (F := PicardGroupoid.pseudofunctor) k q.left Z.hom Z.hom
    (Over.w q) (Over.w q)) (tautFrame_torsorArrow φ)

lemma torsorArrow_compatible {L M : PicardGroupoid Y} (φ : frameTorsor L ⟶ frameTorsor M)
    {Z : Over Y} (q₁ q₂ : Z ⟶ (frameTorsor L).X) :
    (PicardGroupoid.pseudofunctor.presheafHom L M).map q₁.op (torsorArrow φ) =
      (PicardGroupoid.pseudofunctor.presheafHom L M).map q₂.op (torsorArrow φ) := by
  obtain ⟨g, rfl⟩ : ∃ g, g • q₁ = q₂ := ((frameTorsor L).simplyTransitive q₁ q₂).exists
  apply (cancel_epi (frameEquiv L Z (g • q₁))).1
  rw [frameEquiv_restrict_torsorArrow, φ.equivariant, frameEquiv_smul M, frameEquiv_smul L]
  exact (Category.assoc _ _ _).trans (congrArg _ (frameEquiv_restrict_torsorArrow φ q₁))

instance full : (frameFunctor Y).Full where
  map_surjective {L M} φ := by
    obtain ⟨v, hv⟩ := exists_pullback_map_eq (frameTorsor L).X.hom (torsorArrow φ)
      (fun _ q₁ q₂ => torsorArrow_compatible φ q₁ q₂)
    refine ⟨v, realize_hom_ext (A := frameAction L) (B := frameAction M) (frameRep L) (frameRep M)
      (ULift.ext ?_)⟩
    exact (frameEquiv_map v _ (𝟙 _)).trans ((congrArg (tautFrame L ≫ ·) hv).trans
      (tautFrame_torsorArrow φ))

end Frames

end Langlands.Ngo.Hitchin.GmFrame
