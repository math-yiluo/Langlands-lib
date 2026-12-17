import Langlands.AlgebraicGeometry.EtaleFamilyDescent
import Langlands.Geometry.EtaleRestrictionStalk
import Mathlib.Algebra.Group.Shrink

/-!
# Descent of locally realizable assignments

Use the given chart sections to bound the size of the assignment groups and
identify the stalks of their sheaf by restriction to pointed charts.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite
open Langlands.Geometry.EtalePullback Langlands.Geometry.EtaleRestrictionStalk

universe u v

namespace Langlands.AlgebraicGeometry

open EtaleFamilyComponents

namespace EtaleFamilyDescent

variable {X Y : Scheme.{u}} {A : Geometric X → AddCommGrpCat.{v}}
  {R : ∀ U, Set (Values A U)} {U V W : X.Etale}

private lemma restrict_comp (f : V ⟶ U) (g : W ⟶ V) (a : Values A U) :
    restrict g (restrict f a) = restrict (g ≫ f) a := by
  funext p t
  unfold restrict
  rw [Functor.map_comp]
  rfl

/-- Two lifts over the same geometric lift have a common pointed refinement. -/
private lemma refine_lifts (p : Geometric X) (f : V ⟶ U) (g : W ⟶ U)
    (y : (Scheme.pointSmallEtale p.s).fiber.obj V)
    (z : (Scheme.pointSmallEtale p.s).fiber.obj W)
    (h : (Scheme.pointSmallEtale p.s).fiber.map f y =
      (Scheme.pointSmallEtale p.s).fiber.map g z) :
    ∃ (T : X.Etale) (i : T ⟶ V) (j : T ⟶ W) (t : (Scheme.pointSmallEtale p.s).fiber.obj T),
      i ≫ f = j ≫ g ∧ (Scheme.pointSmallEtale p.s).fiber.map i t = y ∧
        (Scheme.pointSmallEtale p.s).fiber.map j t = z := by
  let F := (Scheme.pointSmallEtale p.s).fiber
  let a : F.elementsMk V y ⟶ F.elementsMk U (F.map g z) := Functor.Elements.homMk f h
  let b : F.elementsMk W z ⟶ F.elementsMk U (F.map g z) := Functor.Elements.homMk g rfl
  obtain ⟨T, i, j, e⟩ := IsCofiltered.cospan a b
  exact ⟨T.obj, i.hom, j.hom, T.val, congrArg (fun l => l.hom) e, i.map_val, j.map_val⟩

private lemma restrict_locally (hr : Stable R) : Stable (locally R) := by
  intro U V f a ha p y
  obtain ⟨W, g, z, hz, hg⟩ := ha p ((Scheme.pointSmallEtale p.s).fiber.map f y)
  obtain ⟨T, i, j, t, e, hi, -⟩ := refine_lifts p f g y z hz.symm
  refine ⟨T, i, t, hi, ?_⟩
  rw [restrict_comp, e, ← restrict_comp]
  exact hr j hg

private lemma locally_of_restrictions {a : Values A U}
    (h : a ∈ locally (locally R) U) : a ∈ locally R U := by
  intro p t
  obtain ⟨V, f, y, hy, hf⟩ := h p t
  obtain ⟨W, g, z, hz, hg⟩ := hf p y
  refine ⟨W, g ≫ f, z, ?_, ?_⟩
  · rw [Functor.map_comp]
    exact (congrArg ((Scheme.pointSmallEtale p.s).fiber.map f) hz).trans hy
  · rwa [← restrict_comp]

private def restrictHom (f : V ⟶ U) : Values A U →+ Values A V where
  toFun := restrict f
  map_add' _ _ := rfl
  map_zero' := rfl

private def chartHom (f : Y ⟶ X) [Etale f] (V : Y.Etale) :
    Values A ((siteMap f).obj V) →+ Values (A ∘ Geometric.map f) V where
  toFun := chartValues f V
  map_add' _ _ := rfl
  map_zero' := rfl

/-- A lift to the composite test determines the intermediate geometric point. -/
private lemma chart_injective (f : Y ⟶ X) [Etale f] (V : Y.Etale) :
    Function.Injective (chartValues (A := A) f V) := by
  intro a b h
  funext p t
  cases p with
  | mk K s =>
    obtain ⟨l, hl, rfl⟩ := Over.homMk_surjective t
    change Spec (.of K) ⟶ V.left at l
    replace hl : (l ≫ V.hom) ≫ f = s := (Category.assoc l V.hom f).trans hl
    subst s
    let q : Geometric Y := { K := K, s := l ≫ V.hom }
    let z : (Scheme.pointSmallEtale q.s).fiber.obj V := Over.homMk l rfl
    exact congrFun (congrFun h q) z

private lemma chart_group (f : Y ⟶ X) [Etale f]
    {G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}}
    {d : StalkEquivs G (A ∘ Geometric.map f)} (hd : RepresentsOn R f d) (V : Y.Etale) :
    ∃ B : AddSubgroup (Values A ((siteMap f).obj V)),
      (B : Set _) = locally R ((siteMap f).obj V) ∧ Small.{u} B := by
  let B := (values d V).range.comap (chartHom (A := A) f V)
  refine ⟨B, ?_, ?_⟩
  · ext a
    change chartValues f V a ∈ Set.range (values d V) ↔ _
    rw [(hd V).2]
    constructor
    · rintro ⟨b, hb, e⟩
      exact (chart_injective f V e) ▸ hb
    · exact fun ha => ⟨a, ha, rfl⟩
  · let g : B → Values (A ∘ Geometric.map f) V := fun a => chartValues f V a.val
    have hg : Function.Injective g := fun _ _ h => Subtype.ext (chart_injective f V h)
    exact small_of_injective_of_exists (values d V) hg (fun a => a.property)

private def Charts (R : ∀ U, Set (Values A U)) : Prop :=
  ∀ x : X, ∃ (Y : Scheme.{u}) (f : Y ⟶ X) (_ : Etale f), x ∈ Set.range f ∧
    ∃ (G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}) (d : StalkEquivs G (A ∘ Geometric.map f)),
      RepresentsOn R f d

private lemma chart_at (hc : Charts R) (x : U.left) :
    ∃ (V : X.Etale) (g : V ⟶ U) (B : AddSubgroup (Values A V)),
      x ∈ Set.range g.left ∧ (B : Set _) = locally R V ∧ Small.{u} B := by
  obtain ⟨Y, f, _, ⟨y, hy⟩, G, d, hd⟩ := hc (U.hom x)
  obtain ⟨z, h, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := U.hom) (g := f) x y hy.symm
  obtain ⟨B, hB, hB'⟩ := chart_group f hd (basePullback f U)
  exact ⟨_, basePullbackFst f U, B, ⟨z, h⟩, hB, hB'⟩

/-- One chart per underlying point suffices, including for lifts over arbitrary
algebraically closed fields in the base universe. -/
private lemma cover_lifts {D : U.left → X.Etale} (g : ∀ x, D x ⟶ U)
    (hg : ∀ x, x ∈ Set.range (g x).left)
    (p : Geometric X) (t : (Scheme.pointSmallEtale p.s).fiber.obj U) :
    ∃ (x : U.left) (z : (Scheme.pointSmallEtale p.s).fiber.obj (D x)),
      (Scheme.pointSmallEtale p.s).fiber.map (g x) z = t := by
  let x : U.left := t.left (default : Spec (.of p.K))
  obtain ⟨y, hy⟩ := hg x
  obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (g x).left t.left y hy
  have h : l ≫ (D x).hom = p.s := by
    have e : (g x).left ≫ U.hom = (D x).hom := Over.w ((Scheme.Etale.forget X).map (g x))
    exact (congrArg (l ≫ ·) e.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ U.hom) hl).trans (Over.w t)))
  exact ⟨x, Over.homMk l h, Over.OverMorphism.ext hl⟩

private lemma assignment_group (hr : Stable R) (hc : Charts R) (U : X.Etale) :
    ∃ B : AddSubgroup (Values A U), (B : Set _) = locally R U ∧ Small.{u} B := by
  choose D g B hg hB hs using fun x : U.left => chart_at hc (U := U) x
  let C := ⨅ x, (B x).comap (restrictHom (g x))
  have mem (a : Values A U) : a ∈ C ↔ ∀ x, restrict (g x) a ∈ B x := AddSubgroup.mem_iInf
  refine ⟨C, ?_, ?_⟩
  · ext a
    constructor
    · intro ha
      apply locally_of_restrictions
      intro p t
      obtain ⟨x, z, hz⟩ := cover_lifts g hg p t
      exact ⟨D x, g x, z, hz, hB x ▸ (show restrict (g x) a ∈ (B x : Set _) from (mem a).mp ha x)⟩
    · intro ha
      apply (mem a).mpr
      intro x
      change restrict (g x) a ∈ (B x : Set _)
      rw [hB x]
      exact restrict_locally hr (g x) ha
  · let j : C → ∀ x, B x := fun a x => ⟨restrict (g x) a.val, (mem a.val).mp a.property x⟩
    apply small_of_injective (f := j)
    intro a b h
    apply Subtype.ext
    funext p t
    obtain ⟨x, z, rfl⟩ := cover_lifts g hg p t
    exact congrFun (congrFun (congrArg Subtype.val (congrFun h x)) p) z

private lemma small_sections (hr : Stable R) (hc : Charts R) (U : X.Etale) :
    ∃ (B : AddCommGrpCat.{u}) (j : B →+ Values A U),
      Function.Injective j ∧ Set.range j = locally R U := by
  obtain ⟨B, hB, h⟩ := assignment_group hr hc U
  let e : Shrink.{u} B ≃+ B := Shrink.addEquiv
  refine ⟨AddCommGrpCat.of (Shrink.{u} B), B.subtype.comp e.toAddMonoidHom,
    Subtype.val_injective.comp e.injective, ?_⟩
  rw [← hB]
  ext a
  constructor
  · rintro ⟨x, rfl⟩
    exact (e x).property
  · intro ha
    refine ⟨e.symm ⟨a, ha⟩, ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)

/-- Lift an additive map through an injective map whose range contains its values. -/
private lemma lift_additive {B C : AddCommGrpCat.{u}} {T : Type*} [AddCommGroup T]
    (k : C →+ T) (hk : Function.Injective k) (j : B →+ T)
    (hj : ∀ b, j b ∈ Set.range k) : ∃ i : B ⟶ C, ∀ b, k (i b) = j b := by
  choose i hi using fun b => Set.mem_range.mp (hj b)
  refine ⟨AddCommGrpCat.ofHom (X := B) (Y := C)
    { toFun := i, map_zero' := ?_, map_add' := ?_ }, hi⟩
  · apply hk
    rw [hi, map_zero, map_zero]
  · intro a b
    apply hk
    rw [hi, map_add, map_add, hi, hi]

private lemma presheaf_of_sections (hr : Stable R) (hc : Charts R) :
    ∃ (P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u}) (j : ∀ U, P.obj (op U) →+ Values A U),
      (∀ U, Function.Injective (j U) ∧ Set.range (j U) = locally R U) ∧
      ∀ ⦃U V⦄ (f : V ⟶ U) (b : P.obj (op U)),
        j V (P.map f.op b) = restrict f (j U b) := by
  choose B j hj h using small_sections hr hc
  have aux (U V : X.Etale) (f : V ⟶ U) :
      ∃ i : B U ⟶ B V, ∀ b, j V (i b) = restrict f (j U b) := by
    apply lift_additive (j V) (hj V) ((restrictHom f).comp (j U))
    intro b
    rw [h V]
    apply restrict_locally hr f
    rw [← h U]
    exact ⟨b, rfl⟩
  choose m hm using aux
  let P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u} :=
    { obj := fun U => B U.unop
      map := fun f => m _ _ f.unop
      map_id := by
        intro U
        apply ConcreteCategory.hom_ext
        intro b
        apply hj U.unop
        rw [hm]
        funext p t
        unfold restrict
        rw [unop_id, CategoryTheory.Functor.map_id]
        rfl
      map_comp := by
        intro U V W f g
        apply ConcreteCategory.hom_ext
        intro b
        apply hj W.unop
        rw [ConcreteCategory.comp_apply, hm, hm, hm, restrict_comp]
        rfl }
  exact ⟨P, j, fun U => ⟨hj U, h U⟩, fun _ _ f => hm _ _ f⟩

/-- Glue by evaluating a matching family at one lift in the sieve for each
geometric lift. Cofilteredness makes the result independent of that choice. -/
private lemma sheaf_of_sections (P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u})
    (j : ∀ U, P.obj (op U) →+ Values A U)
    (hj : ∀ U, Function.Injective (j U) ∧ Set.range (j U) = locally R U)
    (hm : ∀ ⦃U V⦄ (f : V ⟶ U) (b : P.obj (op U)),
      j V (P.map f.op b) = restrict f (j U b)) :
    Presheaf.IsSheaf X.smallEtaleTopology P := by
  apply Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat.{u})
  rw [isSheaf_iff_isSheaf_of_type]
  intro U S hS b hb
  choose D g hg z hz using fun (p : Geometric X) (t : (Scheme.pointSmallEtale p.s).fiber.obj U) =>
    (Scheme.pointSmallEtale p.s).jointly_surjective S hS t
  let a : Values A U := fun p t => j (D p t) (b (g p t) (hg p t)) p (z p t)
  have ha (V : X.Etale) (f : V ⟶ U) (hf : S f) : restrict f a = j V (b f hf) := by
    funext p y
    let t := (Scheme.pointSmallEtale p.s).fiber.map f y
    obtain ⟨T, i, k, w, e, hi, hk⟩ := refine_lifts p (g p t) f (z p t) y (hz p t)
    have eq : P.map i.op (b (g p t) (hg p t)) = P.map k.op (b f hf) := hb i k (hg p t) hf e
    have eq' := congrArg (j T) eq
    rw [hm, hm] at eq'
    have eq'' := congrFun (congrFun eq' p) w
    unfold restrict at eq''
    rw [hi, hk] at eq''
    exact eq''
  have ha' : a ∈ locally R U := by
    apply locally_of_restrictions
    intro p t
    refine ⟨D p t, g p t, z p t, hz p t, ?_⟩
    rw [ha _ _ (hg p t), ← (hj _).2]
    exact ⟨_, rfl⟩
  rw [← (hj U).2] at ha'
  obtain ⟨c, hc⟩ := ha'
  refine ⟨c, ?_, ?_⟩
  · intro V f hf
    apply (hj V).1
    change j V (P.map f.op c) = _
    rw [hm, hc, ha _ _ hf]
  · intro d hd
    apply (hj U).1
    rw [hc]
    funext p t
    have eq : P.map (g p t).op d = b (g p t) (hg p t) := hd _ _
    have eq' := congrArg (j (D p t)) eq
    rw [hm] at eq'
    have eq'' := congrFun (congrFun eq' p) (z p t)
    unfold restrict at eq''
    rw [hz] at eq''
    exact eq''

private lemma iso_of_common_image {B C : AddCommGrpCat.{u}} {T : Type*} [AddCommGroup T]
    (j : B →+ T) (k : C →+ T) (hj : Function.Injective j) (hk : Function.Injective k)
    (h : Set.range j = Set.range k) : ∃ i : B ≅ C, ∀ b, k (i.hom b) = j b := by
  obtain ⟨i, hi⟩ := lift_additive k hk j (fun b => by rw [← h]; exact ⟨b, rfl⟩)
  have bi : Function.Bijective i.hom := by
    constructor
    · intro a b he
      apply hj
      rw [← hi, ← hi]
      exact congrArg k he
    · intro c
      obtain ⟨b, hb⟩ : k c ∈ Set.range j := by rw [h]; exact ⟨c, rfl⟩
      exact ⟨b, hk ((hi b).trans hb)⟩
  exact ⟨(AddEquiv.ofBijective i.hom bi).toAddCommGrpIso, hi⟩

private lemma values_natural {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
    (e : StalkEquivs F A) (f : V ⟶ U) (b : F.obj.obj (op U)) :
    values e V (F.obj.map f.op b) = restrict f (values e U b) := by
  funext p t
  exact congrArg (e p) ((Scheme.pointSmallEtale p.s).toPresheafFiber_w_apply f t F.obj b)

section Comparison

variable {F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}}
  (j : ∀ U, F.obj.obj (op U) →+ Values A U)
  (hj : ∀ U, Function.Injective (j U) ∧ Set.range (j U) = locally R U)
  (hm : ∀ ⦃U V⦄ (g : V ⟶ U) (b : F.obj.obj (op U)),
    j V (F.obj.map g.op b) = restrict g (j U b))
  (f : Y ⟶ X) [Etale f] {G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}}
  {d : StalkEquivs G (A ∘ Geometric.map f)}

include hj hm in
/-- Identify two sheaves on the chart by their geometric evaluations.
The global evaluations here only need to be natural on sections. -/
private lemma compare_chart (hd : RepresentsOn R f d) :
    ∃ i : (restriction f _).obj F ≅ G,
      ∀ (V : Y.Etale) (b : F.obj.obj (op ((siteMap f).obj V))),
        values d V (i.hom.hom.app (op V) b) = chartValues f V (j _ b) := by
  have aux (V : Y.Etale) : ∃ i : F.obj.obj (op ((siteMap f).obj V)) ≅ G.obj.obj (op V),
      ∀ b, values d V (i.hom b) = chartValues f V (j _ b) := by
    let U := (siteMap f).obj V
    apply iso_of_common_image ((chartHom f V).comp (j U)) (values d V)
      ((chart_injective f V).comp (hj U).1) (hd V).1
    change Set.range (chartValues f V ∘ j U) = _
    rw [Set.range_comp, (hj U).2, (hd V).2]
  choose i hi using aux
  have nat : ∀ {V W : Y.Etaleᵒᵖ} (g : V ⟶ W),
      ((restriction f _).obj F).obj.map g ≫ (i W.unop).hom =
        (i V.unop).hom ≫ G.obj.map g := by
    intro V W g
    apply ConcreteCategory.hom_ext
    intro b
    change F.obj.obj (op ((siteMap f).obj V.unop)) at b
    apply (hd W.unop).1
    change values d W.unop ((i W.unop).hom
      (F.obj.map ((siteMap f).map g.unop).op b)) =
      values d W.unop (G.obj.map g.unop.op ((i V.unop).hom b))
    rw [hi, hm, values_natural, hi]
    rfl
  exact ⟨ObjectProperty.isoMk _ (NatIso.ofComponents (fun V => i V.unop) nat), hi⟩

/-- A pointed chart identifies the stalk compatibly with germs on chart tests. -/
private lemma chart_stalk (i : (restriction f _).obj F ≅ G)
    (hi : ∀ (V : Y.Etale) (b : F.obj.obj (op ((siteMap f).obj V))),
      values d V (i.hom.hom.app (op V) b) = chartValues f V (j _ b))
    (q : Geometric Y) :
    ∃ e : ((Scheme.pointSmallEtale (q.map f).s).sheafFiber.obj F : AddCommGrpCat) ≃+ A (q.map f),
      ∀ (V : Y.Etale) (t : (Scheme.pointSmallEtale q.s).fiber.obj V)
        (b : F.obj.obj (op ((siteMap f).obj V))),
        e ((Scheme.pointSmallEtale (q.map f).s).toPresheafFiber ((siteMap f).obj V)
          ((Over.map f).map t) F.obj b) = chartValues f V (j _ b) q t := by
  let α := ((restrictionSheafFiberIso f q.s AddCommGrpCat.{u}).app F).addCommGroupIsoToAddEquiv
  let β := ((Scheme.pointSmallEtale q.s).sheafFiber.mapIso i).addCommGroupIsoToAddEquiv
  refine ⟨α.symm.trans (β.trans (d q)), ?_⟩
  intro V t b
  let a := (Scheme.pointSmallEtale q.s).toPresheafFiber V t ((restriction f _).obj F).obj b
  have ha : α a = (Scheme.pointSmallEtale (q.map f).s).toPresheafFiber ((siteMap f).obj V)
      ((Over.map f).map t) F.obj b := by
    exact DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom
      (toPresheafFiber_restrictionSheafFiberIso_hom f q.s _ F V t)) b
  have hb : β a = (Scheme.pointSmallEtale q.s).toPresheafFiber V t G.obj
      (i.hom.hom.app (op V) b) :=
    (Scheme.pointSmallEtale q.s).toPresheafFiber_naturality_apply i.hom.hom V t b
  change d q (β (α.symm _)) = _
  erw [← ha, α.symm_apply_apply, hb]
  exact congrFun (congrFun (hi V b) q) t

include hj hm in
/-- Extend the germ formula to all base tests by pulling them back to the chart. -/
private lemma stalk_from_chart (hd : RepresentsOn R f d) (q : Geometric Y) :
    ∃ e : ((Scheme.pointSmallEtale (q.map f).s).sheafFiber.obj F : AddCommGrpCat) ≃+ A (q.map f),
      ∀ (U : X.Etale) (t : (Scheme.pointSmallEtale (q.map f).s).fiber.obj U)
        (b : F.obj.obj (op U)), e ((Scheme.pointSmallEtale (q.map f).s).toPresheafFiber
          U t F.obj b) = j U b (q.map f) t := by
  obtain ⟨i, hi⟩ := compare_chart j hj hm f hd
  obtain ⟨e, he⟩ := chart_stalk j f (d := d) i hi q
  refine ⟨e, fun U t b => ?_⟩
  let V := basePullback f U
  let g := basePullbackFst f U
  let z : (Scheme.pointSmallEtale q.s).fiber.obj V :=
    basePullbackPoint f q.s (Functor.elementsMk _ U t)
  let w : (Scheme.pointSmallEtale (q.map f).s).fiber.obj ((siteMap f).obj V) := (Over.map f).map z
  have hw : (Scheme.pointSmallEtale (q.map f).s).fiber.map g w = t :=
    Over.OverMorphism.ext (Limits.pullback.lift_fst _ _ _)
  have h := he V z (F.obj.map g.op b)
  rw [hm] at h
  change e ((Scheme.pointSmallEtale (q.map f).s).toPresheafFiber _ w F.obj (F.obj.map g.op b)) =
    j U b (q.map f) ((Scheme.pointSmallEtale (q.map f).s).fiber.map g w) at h
  rw [GrothendieckTopology.Point.toPresheafFiber_w_apply, hw] at h
  exact h

include hj hm in
private lemma stalk_equiv (hc : Charts R) (p : Geometric X) :
    ∃ e : ((Scheme.pointSmallEtale p.s).sheafFiber.obj F : AddCommGrpCat) ≃+ A p,
      ∀ (U : X.Etale) (t : (Scheme.pointSmallEtale p.s).fiber.obj U)
        (b : F.obj.obj (op U)), e ((Scheme.pointSmallEtale p.s).toPresheafFiber U t F.obj b) =
          j U b p t := by
  cases p with
  | mk K s =>
    obtain ⟨Y, f, _, ⟨y, hy⟩, G, d, hd⟩ := hc (s default)
    obtain ⟨l, rfl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed f s y hy
    exact stalk_from_chart j hj hm f hd { K := K, s := l }

end Comparison

private lemma realization (hr : Stable R) (hc : Charts R) :
    ∃ (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (e : StalkEquivs F A),
      RepresentsFamilies R e := by
  obtain ⟨P, j, hj, hm⟩ := presheaf_of_sections hr hc
  let F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u} := ⟨P, sheaf_of_sections P j hj hm⟩
  choose e he using stalk_equiv (F := F) j hj hm hc
  refine ⟨F, e, fun U => ?_⟩
  have eq : values (F := F) e U = j U := by
    apply AddMonoidHom.ext
    intro b
    funext p t
    exact he p U t b
  rw [eq]
  exact hj U

end EtaleFamilyDescent

open EtaleFamilyDescent

/-- Locally represented component assignments descend, and comparison on
any representing chart is unique when it preserves geometric values. -/
theorem etaleFamilyDescent : EtaleFamilyDescentStatement.{u, v} := by
  intro X A R hr hc
  refine ⟨realization hr hc, ?_⟩
  intro F e he Y f _ G d hd
  obtain ⟨i, hi⟩ := compare_chart (F := F) (values e) he (fun _ _ => values_natural e) f hd
  refine ⟨i, hi, ?_⟩
  intro k hk
  apply Iso.ext
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  intro b
  exact (hd V.unop).1 ((hk V.unop b).trans (hi V.unop b).symm)

end Langlands.AlgebraicGeometry
