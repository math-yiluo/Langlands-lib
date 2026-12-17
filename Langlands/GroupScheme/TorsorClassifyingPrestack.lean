import Langlands.GroupScheme.TorsorPseudofunctor
import Langlands.GroupScheme.TorsorTwistDescent

/-! # Descent of equivariant isomorphisms of scheme torsors -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits CategoryTheory.Bicategory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1000000

namespace Langlands.GroupScheme.FppfTorsor.ArrowDescent

variable {S : Scheme.{u}} {G : GroupScheme S} {X Y Z T W : Over S}

abbrev Obj (G : GroupScheme S) (X : Over S) := (classifying G).obj (.mk (op X))
abbrev tor (P : Obj G X) : Fiber G X := (show ULiftHom.{u+1} (Fiber G X) from P).objDown
abbrev res (a : T ⟶ X) (P : Obj G X) : Obj G T :=
  ((classifying G).map a.op.toLoc).toFunctor.obj P
abbrev lower {P Q : Obj G X} (e : P ⟶ Q) : tor P ⟶ tor Q :=
  (show ULift.{u+1} (tor P ⟶ tor Q) from e).down
abbrev und {P Q : Obj G X} (e : P ⟶ Q) : (tor P).X.left ⟶ (tor Q).X.left :=
  (lower e).iso.hom.left
abbrev pr (a : T ⟶ X) (P : Obj G X) := projection G a (tor P)

abbrev Pt (P : Obj G X) (a : T ⟶ X) := Over.mk a.left ⟶ (tor P).X
abbrev Sec (P : Obj G X) := Over.mk (𝟙 X.left) ⟶ (tor P).X

def proj (a : T ⟶ X) (P : Obj G X) : Sec (res a P) ≃ Pt P a :=
  ((tor P).pullbackPointsEquiv a.left (Over.mk (𝟙 T.left))).trans
    (Iso.homCongr (Over.isoMk (Iso.refl T.left) (by simp)) (Iso.refl _))

lemma proj_left (a : T ⟶ X) (P : Obj G X) (x : Sec (res a P)) :
    (proj a P x).left = x.left ≫ pr a P := by
  change 𝟙 _ ≫ (x.left ≫ pr a P) ≫ 𝟙 _ = _
  simp

abbrev actSec {P Q : Obj G X} (e : P ⟶ Q) (x : Sec P) : Sec Q := x ≫ (lower e).iso.hom

abbrev transfer {P : Obj G X} {Q : Obj G Y} {a : T ⟶ X} {b : T ⟶ Y}
    (e : res a P ⟶ res b Q) (x : Pt P a) : Pt Q b :=
  proj b Q (actSec e ((proj a P).symm x))

section
variable {C : Type (u+1)} [Category.{u} C] (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u+1,u+1})
  {A B D : C}

def compare (g : A ⟶ B) (a : B ⟶ D) (r : A ⟶ D) (h : g ≫ a = r)
    (M : F.obj (.mk (op D))) :
    (F.map g.op.toLoc).toFunctor.obj ((F.map a.op.toLoc).toFunctor.obj M) ⟶
      (F.map r.op.toLoc).toFunctor.obj M :=
  (F.mapComp' a.op.toLoc g.op.toLoc r.op.toLoc (by subst r; rfl)).inv.toNatTrans.app M

def mapArrow (g : A ⟶ B) {M N : F.obj (.mk (op B))} (d : M ⟶ N) :=
  (F.map g.op.toLoc).toFunctor.map d
end

abbrev cmp (g : W ⟶ T) (a : T ⟶ X) (r : W ⟶ X) (h : g ≫ a = r) (P : Obj G X) :
    res g (res a P) ⟶ res r P :=
  compare (classifying G) g a r h P

@[reassoc] lemma cmp_pr (g : W ⟶ T) (a : T ⟶ X) (r : W ⟶ X) (h : g ≫ a = r) (P : Obj G X) :
    und (cmp g a r h P) ≫ pr r P = pr g (res a P) ≫ pr a P := by
  subst r
  unfold cmp compare
  erw [Pseudofunctor.mapComp'_eq_mapComp]
  exact reindexComp_projection G g a (tor P)

abbrev rmap (g : W ⟶ T) {A B : Obj G T} (e : A ⟶ B) : res g A ⟶ res g B :=
  mapArrow (classifying G) g e

@[reassoc] lemma rmap_pr (g : W ⟶ T) {A B : Obj G T} (e : A ⟶ B) :
    und (rmap g e) ≫ pr g B = pr g A ≫ und e := reindex_map_projection G g (lower e)

lemma und_comp {A B C : Obj G T} (e : A ⟶ B) (d : B ⟶ C) :
    und (e ≫ d) = und e ≫ und d := rfl

lemma lift_left (a : T ⟶ X) (P : Obj G X) (x : Pt P a) :
    ((proj a P).symm x).left ≫ pr a P = x.left := by
  rw [← proj_left, Equiv.apply_symm_apply]

/-- Group elements over an arbitrary test are viewed in the fibre by pulling back. -/
def groupPt (G : GroupScheme S) (a : T ⟶ X) :
    (T ⟶ G.X) ≃* (Over.mk a.left ⟶ ((baseChange X.hom).obj G).X) :=
  let e : (Over.map X.hom).obj (Over.mk a.left) ≅ T := Over.isoMk (Iso.refl _) (by simp)
  let d : (T ⟶ G.X) ≃* ((Over.map X.hom).obj (Over.mk a.left) ⟶ G.X) :=
    { Iso.homCongr e.symm (Iso.refl _) with
      map_mul' := by intro x y; simp [MonObj.comp_mul] }
  d.trans (baseChangePointsEquiv X.hom G _).symm

lemma groupPt_left (a : T ⟶ X) (k : T ⟶ G.X) :
    (groupPt G a k).left ≫ pullback.fst G.X.hom X.hom = k.left := by
  change (baseChangePointsEquiv X.hom G _ ((baseChangePointsEquiv X.hom G _).symm _)).left = _
  rw [MulEquiv.apply_symm_apply]
  change 𝟙 _ ≫ k.left ≫ 𝟙 _ = _
  simp

lemma group_ext {U : Over X.left} {k l : U ⟶ ((baseChange X.hom).obj G).X}
    (h : k.left ≫ pullback.fst G.X.hom X.hom = l.left ≫ pullback.fst G.X.hom X.hom) :
    k = l := by
  apply (baseChangePointsEquiv X.hom G U).injective
  exact Over.OverMorphism.ext h

lemma proj_smul (a : T ⟶ X) (P : Obj G X) (k : T ⟶ G.X) (x : Sec (res a P)) :
    proj a P (groupPt G (𝟙 T) k • x) = groupPt G a k • proj a P x := by
  let i : Over.mk a.left ⟶ (Over.map a.left).obj (Over.mk (𝟙 T.left)) :=
    Over.homMk (𝟙 _) (by simp)
  let e := groupComparison G a
  let y : Over.mk (𝟙 T.left) ⟶ ((tor P).pullback a.left).X := x
  let l := groupPt G (𝟙 T) k
  have aux (z : Sec (res a P)) : proj a P z = i ≫ (tor P).pullbackPointsEquiv a.left _ z :=
    by unfold proj; simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]; rfl
  rw [aux, aux]
  change i ≫ (tor P).pullbackPointsEquiv a.left _
    (l • (show _ ⟶ (((tor P).pullback a.left).changeGroup e).X from x)) = _
  rw [changeGroup_smul, pullbackPointsEquiv_smul, ModObj.comp_smul]
  congr 1
  apply group_ext
  simp only [Over.comp_left, i, Over.homMk_left, Category.id_comp, baseChangePointsEquiv_left,
    Category.assoc, e, groupComparison, Descent.pullbackComparison_inv_fst, l, groupPt_left]

variable {P : Obj G X} {Q : Obj G Y} {a : T ⟶ X} {b : T ⟶ Y}

lemma transfer_smul (e : res a P ⟶ res b Q) (k : T ⟶ G.X) (x : Pt P a) :
    transfer e (groupPt G a k • x) = groupPt G b k • transfer e x := by
  obtain ⟨y, rfl⟩ := (proj a P).surjective x
  unfold transfer actSec
  rw [← proj_smul, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    (lower e).equivariant, proj_smul]

section General
variable {C : Type (u+1)} [Category.{u} C]
    (F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u+1,u+1}) {B : C}
    {I : Type (u+1)} {U : I → C} (f : ∀ i, U i ⟶ B)
    {M N : F.obj (.mk (op B))}

/-- A morphism between the descent data of two objects respects every refinement
between members of the family. -/
lemma refinement (d : (F.toDescentData f).obj M ⟶ (F.toDescentData f).obj N)
    {i j : I} (g : U j ⟶ U i) (h : g ≫ f i = f j) :
    compare F g (f i) (f j) h M ≫ d.hom j =
      mapArrow F g (d.hom i) ≫ compare F g (f i) (f j) h N := by
  unfold compare mapArrow
  have e := ((Pseudofunctor.DescentData.subtypeCompatibleHomEquiv F f).symm d).property
    i j (Over.mk (f j)) (Over.homMk g h) (𝟙 _) (by apply Over.OverMorphism.ext; simpa using h)
  change pullHom (F := F) (M₁ := M) (M₂ := N) (f₁ := f i) (f₂ := f i) (d.hom i) g
      (f j) (f j) h h = pullHom (F := F) (M₁ := M) (M₂ := N) (f₁ := f j) (f₂ := f j)
      (d.hom j) (𝟙 _) (f j) (f j) at e
  rw [pullHom_id] at e
  have e' := map_eq_pullHom (F := F) (M₁ := M) (M₂ := N) (f₁ := f i) (f₂ := f i)
    (d.hom i) g (f j) (f j) h h
  rw [e] at e'
  rw [e', Category.assoc, Category.assoc, Cat.Hom.hom_inv_id_toNatTrans_app, Category.comp_id]
end General

section Matching
variable {R : Sieve X.left} {V U : Over X.left} {P Q : Obj G X}

abbrev test (X : Over S) (V : Over X.left) : Over S := (Over.map X.hom).obj V
abbrev arrow (X : Over S) (V : Over X.left) : test X V ⟶ X := Over.homMk V.hom rfl
abbrev index (R : Sieve X.left) := {V : Over X.left // R V.hom}
abbrev arrows (X : Over S) (R : Sieve X.left) (i : index (X := X) R) := arrow X i.val

/-- Arrows between the two canonical descent data for a sieve. -/
abbrev Matching (R : Sieve X.left) (P Q : Obj G X) :=
  ((classifying G).toDescentData (arrows X R)).obj P ⟶
    ((classifying G).toDescentData (arrows X R)).obj Q

abbrev component (d : Matching R P Q) (U : Over X.left) (h : R U.hom) :
    res (arrow X U) P ⟶ res (arrow X U) Q := d.hom ⟨U, h⟩

abbrev evaluate (d : Matching R P Q) (U : Over X.left) (h : R U.hom) (p : U ⟶ (tor P).X) :
    U ⟶ (tor Q).X := transfer (component d U h) p

lemma evaluate_smul (d : Matching R P Q) (U : Over X.left) (h : R U.hom)
    (l : U ⟶ ((baseChange X.hom).obj G).X) (p : U ⟶ (tor P).X) :
    evaluate d U h (l • p) = l • evaluate d U h p := by
  obtain ⟨k, hk⟩ := (groupPt G (arrow X U)).surjective l
  subst l
  exact transfer_smul (component d U h) k p

lemma component_refine (d : Matching R P Q) (g : V ⟶ U) (hu : R U.hom) (hv : R V.hom) :
    let k := (Over.map X.hom).map g
    let h : k ≫ arrow X U = arrow X V := Over.OverMorphism.ext (Over.w g)
    cmp k (arrow X U) (arrow X V) h P ≫ component d V hv =
      rmap k (component d U hu) ≫ cmp k (arrow X U) (arrow X V) h Q :=
  refinement (classifying G) (arrows X R) (M := P) (N := Q) d (i := ⟨U, hu⟩) (j := ⟨V, hv⟩)
    ((Over.map X.hom).map g) (Over.OverMorphism.ext (Over.w g))

lemma component_projection (d : Matching R P Q) (g : V ⟶ U) (hu : R U.hom) (hv : R V.hom) :
    let k := (Over.map X.hom).map g
    let h : k ≫ arrow X U = arrow X V := Over.OverMorphism.ext (Over.w g)
    und (cmp k (arrow X U) (arrow X V) h P) ≫ und (component d V hv) ≫ pr (arrow X V) Q =
      pr k (res (arrow X U) P) ≫ und (component d U hu) ≫ pr (arrow X U) Q := by
  have e := congrArg und (component_refine d g hu hv)
  rw [und_comp, und_comp] at e
  dsimp only
  rw [← Category.assoc, e, Category.assoc, cmp_pr, rmap_pr_assoc]

/-- Evaluate the component at a refinement by using a point of the original
pulled-back torsor, with its prescribed base coordinate. -/
lemma evaluate_refine (d : Matching R P Q) (g : V ⟶ U) (hu : R U.hom) (hv : R V.hom)
    (p : V ⟶ (tor P).X) (z : V.left ⟶ (tor (res (arrow X U) P)).X.left)
    (hz : z ≫ pr (arrow X U) P = p.left)
    (hg : z ≫ (tor (res (arrow X U) P)).X.hom = g.left) :
    (evaluate d V hv p).left = z ≫ und (component d U hu) ≫ pr (arrow X U) Q := by
  let k := (Over.map X.hom).map g
  let h : k ≫ arrow X U = arrow X V := Over.OverMorphism.ext (Over.w g)
  let y : Pt (res (arrow X U) P) k := Over.homMk z hg
  let w := (proj k (res (arrow X U) P)).symm y
  have hw : w.left ≫ pr k (res (arrow X U) P) = z := lift_left k _ y
  have e : (proj (arrow X V) P).symm p = actSec (cmp k _ _ h P) w := by
    apply (proj (arrow X V) P).injective
    rw [Equiv.apply_symm_apply]
    apply Over.OverMorphism.ext
    rw [proj_left]
    change p.left = (w.left ≫ und (cmp k _ _ h P)) ≫ _
    rw [Category.assoc, cmp_pr, ← Category.assoc, hw, hz]
  unfold evaluate transfer
  rw [e, proj_left]
  change ((w.left ≫ und (cmp k _ _ h P)) ≫ und (component d V hv)) ≫ pr (arrow X V) Q = _
  rw [Category.assoc, Category.assoc, component_projection d g hu hv, ← Category.assoc, hw]

lemma evaluate_nat (d : Matching R P Q) (g : V ⟶ U) (hu : R U.hom) (hv : R V.hom)
    (p : U ⟶ (tor P).X) : evaluate d V hv (g ≫ p) = g ≫ evaluate d U hu p := by
  let y := (proj (arrow X U) P).symm p
  have ey : y.left ≫ pr (arrow X U) P = p.left := lift_left _ _ _
  have hy : y.left ≫ (tor (res (arrow X U) P)).X.hom = 𝟙 U.left := Over.w y
  apply Over.OverMorphism.ext
  rw [evaluate_refine d g hu hv _ (g.left ≫ y.left) (by rw [Category.assoc, ey]; rfl)
    (by rw [Category.assoc, hy, Category.comp_id])]
  change _ = g.left ≫ (proj (arrow X U) Q (actSec (component d U hu) y)).left
  rw [proj_left]
  change _ = g.left ≫ (y.left ≫ und (component d U hu)) ≫ _
  simp only [Category.assoc]

abbrev coverOn (R : Sieve X.left) (U : Over X.left) :=
  (Sieve.overEquiv U).symm (R.pullback U.hom)

lemma mem_coverOn (g : V ⟶ U) : coverOn (X := X) R U g ↔ R V.hom := by
  change R (g.left ≫ U.hom) ↔ _
  rw [Over.w]

variable (hR : R ∈ Scheme.fppfTopology X.left)
include hR
lemma coverOn_mem (U : Over X.left) :
    coverOn (X := X) R U ∈ Scheme.fppfTopology.over X.left U := by
  rw [GrothendieckTopology.mem_over_iff, coverOn, OrderIso.apply_symm_apply]
  exact Scheme.fppfTopology.pullback_stable _ hR

lemma local_ext {B : Over X.left} {x y : U ⟶ B}
    (h : ∀ ⦃V : Over X.left⦄ (g : V ⟶ U), R V.hom → g ≫ x = g ≫ y) : x = y := by
  have hs : Presieve.IsSheaf (Scheme.fppfTopology.over X.left) (yoneda.obj B) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  exact (hs.isSeparated _ (coverOn_mem hR U)).ext
    (fun _ g hg => h g ((mem_coverOn (X := X) g).mp hg))

/-- The restrictions of the universal point give a compatible family in the
representable sheaf of the target torsor. -/
lemma glue (d : Matching R P Q) :
    ∃ m : (tor P).X ⟶ (tor Q).X, ∀ ⦃U : Over X.left⦄ (p : U ⟶ (tor P).X)
      (hu : R U.hom), p ≫ m = evaluate d U hu p := by
  have hs : Presieve.IsSheaf (Scheme.fppfTopology.over X.left) (yoneda.obj (tor Q).X) :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  let x : Presieve.FamilyOfElements (yoneda.obj (tor Q).X) (coverOn (X := X) R (tor P).X).arrows :=
    fun {U} p hp => evaluate d U ((mem_coverOn (X := X) p).mp hp) p
  have hx : x.Compatible := by
    rw [Presieve.compatible_iff_sieveCompatible]
    intro U V p g hp
    exact evaluate_nat d g _ _ p
  obtain ⟨m, hm, _⟩ := hs _ (coverOn_mem hR (tor P).X) x hx
  exact ⟨m, fun _ p hu => hm p ((mem_coverOn (X := X) p).mpr hu)⟩

lemma glue_equivariant (d : Matching R P Q) (m : (tor P).X ⟶ (tor Q).X)
    (hm : ∀ ⦃U : Over X.left⦄ (p : U ⟶ (tor P).X) (hu : R U.hom),
      p ≫ m = evaluate d U hu p)
    {U : Over X.left} (k : U ⟶ ((baseChange X.hom).obj G).X) (p : U ⟶ (tor P).X) :
    (k • p) ≫ m = k • (p ≫ m) := by
  apply local_ext hR
  intro V g hv
  rw [← Category.assoc, ModObj.comp_smul, hm _ hv, evaluate_smul, ModObj.comp_smul,
    ← Category.assoc, hm _ hv]

omit hR in
lemma evaluate_map (e : P ⟶ Q) (U : Over X.left) (hu : R U.hom) (p : U ⟶ (tor P).X) :
    evaluate (((classifying G).toDescentData (arrows X R)).map e) U hu p =
      p ≫ (lower e).iso.hom := by
  apply Over.OverMorphism.ext
  unfold evaluate transfer
  rw [proj_left]
  change (((proj (arrow X U) P).symm p).left ≫ und (rmap (arrow X U) e)) ≫
    pr (arrow X U) Q = p.left ≫ und e
  rw [Category.assoc, rmap_pr, ← Category.assoc, lift_left]

omit hR in
lemma lower_injective : Function.Injective (lower (P := P) (Q := Q)) := by
  intro e f h
  exact ULift.ext h

omit hR in
/-- Evaluating on the universal point over the pulled-back source recovers the
entire component of a matching morphism. -/
lemma recover (d : Matching R P Q) (m : (tor P).X ⟶ (tor Q).X)
    (hm : ∀ ⦃U : Over X.left⦄ (p : U ⟶ (tor P).X) (hu : R U.hom),
      p ≫ m = evaluate d U hu p) (U : Over X.left) (hu : R U.hom) :
    pr (arrow X U) P ≫ m.left = und (component d U hu) ≫ pr (arrow X U) Q := by
  let A := (tor (res (arrow X U) P)).X
  let V : Over X.left := (Over.map U.hom).obj A
  let g : V ⟶ U := Over.homMk A.hom rfl
  let p : V ⟶ (tor P).X := Over.homMk (pr (arrow X U) P) Limits.pullback.condition
  have hv : R V.hom := R.downward_closed hu g.left
  have he := evaluate_refine d g hu hv p (𝟙 A.left) (Category.id_comp _) (Category.id_comp _)
  rw [← hm p hv] at he
  exact he.trans (Category.id_comp _)

lemma map_bijective (P Q : Obj G X) :
    Function.Bijective (((classifying G).toDescentData (arrows X R)).map :
      (P ⟶ Q) → Matching R P Q) := by
  constructor
  · intro e f hef
    apply lower_injective
    apply Hom.ext
    apply Iso.ext
    apply local_ext hR
    intro U p hu
    rw [← evaluate_map e U hu, ← evaluate_map f U hu, hef]
  · intro d
    obtain ⟨m, hm⟩ := glue hR d
    let a : (tor P).EquivariantMap (tor Q).X := ⟨m, glue_equivariant hR d m hm⟩
    let e : P ⟶ Q := ULift.up (a.toHom (Q := tor Q))
    refine ⟨e, ?_⟩
    apply Pseudofunctor.DescentData.hom_ext
    rintro ⟨U, hu⟩
    change rmap (arrow X U) e = component d U hu
    apply lower_injective
    apply hom_ext_projection G (arrow X U)
    change und (rmap (arrow X U) e) ≫ pr (arrow X U) Q =
      und (component d U hu) ≫ pr (arrow X U) Q
    rw [rmap_pr]
    exact recover d m hm U hu

end Matching

lemma sieve_eq (J : Sieve X) : Sieve.ofArrows _ (arrows X (Sieve.overEquiv X J)) = J := by
  apply (Sieve.overEquiv X).injective
  rw [Sieve.overEquiv_ofArrows]
  apply le_antisymm
  · intro V f hf
    obtain ⟨i, k, rfl⟩ := (Sieve.mem_ofArrows_iff _ _ _).mp hf
    exact (Sieve.overEquiv X J).downward_closed i.property k
  · intro V f hf
    exact Sieve.ofArrows_mk _ (fun i : index (X := X) (Sieve.overEquiv X J) => i.val.hom)
      ⟨Over.mk f, hf⟩

end Langlands.GroupScheme.FppfTorsor.ArrowDescent

namespace Langlands.GroupScheme.FppfTorsor

/-- Equivariant isomorphisms of scheme torsors descend for the fppf topology. -/
theorem classifying_isPrestack {S : Scheme.{u}} (G : GroupScheme S) :
    (classifying G).IsPrestack (Scheme.fppfTopology.over S) := by
  apply Pseudofunctor.IsPrestack.of_isPrestackFor
  intro X J hJ
  let R := Sieve.overEquiv X J
  have hR : R ∈ Scheme.fppfTopology X.left := hJ
  have he : Sieve.generate J.arrows =
      Sieve.generate (Presieve.ofArrows _ (ArrowDescent.arrows X R)) :=
    (Sieve.generate_sieve J).trans (ArrowDescent.sieve_eq J).symm
  rw [(classifying G).isPrestackFor_iff_of_sieve_eq he,
    Pseudofunctor.isPrestackFor_ofArrows_iff,
    Functor.FullyFaithful.nonempty_iff_map_bijective]
  exact ArrowDescent.map_bijective hR

end Langlands.GroupScheme.FppfTorsor
