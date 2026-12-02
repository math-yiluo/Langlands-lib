import Langlands.GroupScheme.Torus.ToricPairingComparison

/-! # Specializing multiplication comparisons on a self-product -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.MonObj
open Langlands.Scheme.Modules Langlands.SchemeModule

namespace Langlands.GroupScheme.ToricPairing

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000
set_option quotPrecheck false

local notation "pb" => Scheme.Modules.pullback

section ProductBaseChange

variable {S S' : Scheme.{u}} {X : Over S} {X' : Over S'}
  {b : S' ⟶ S} (j : X'.left ⟶ X.left) (hj : j ≫ X.hom = X'.hom ≫ b)

/-- The map of actual self-products induced by a scheme map over a map of bases. -/
def squareMap : square X' ⟶ square X :=
  pullback.lift (pullback.fst X'.hom X'.hom ≫ j) (pullback.snd X'.hom X'.hom ≫ j)
    (by simp only [Category.assoc, hj, pullback.condition_assoc])

@[reassoc (attr := simp)]
lemma squareMap_fst : squareMap j hj ≫ pullback.fst X.hom X.hom = pullback.fst X'.hom X'.hom ≫ j :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma squareMap_snd : squareMap j hj ≫ pullback.snd X.hom X.hom = pullback.snd X'.hom X'.hom ≫ j :=
  pullback.lift_snd _ _ _

lemma squareMap_isPullback (h : IsPullback j X'.hom X.hom b) :
    IsPullback (squareMap j hj) (pullback.fst X'.hom X'.hom ≫ X'.hom)
      (pullback.fst X.hom X.hom ≫ X.hom) b := by
  have hw : IsPullback (squareMap j hj ≫ pullback.snd X.hom X.hom)
      (pullback.fst X'.hom X'.hom) X.hom (j ≫ X.hom) := by
    rw [squareMap_snd, hj]
    exact (IsPullback.of_hasPullback X'.hom X'.hom).flip.paste_horiz h
  exact (hw.of_right (squareMap_fst j hj) (IsPullback.of_hasPullback X.hom X.hom).flip).paste_vert h

lemma mapFirst_squareMap {m : X ⟶ X} {m' : X' ⟶ X'}
    (hm : m'.left ≫ j = j ≫ m.left) :
    mapFirst m' ≫ squareMap j hj = squareMap j hj ≫ mapFirst m := by
  apply pullback.hom_ext <;> simp [mapFirst, Category.assoc, hm]

lemma mapSecond_squareMap {m : X ⟶ X} {m' : X' ⟶ X'}
    (hm : m'.left ≫ j = j ≫ m.left) :
    mapSecond m' ≫ squareMap j hj = squareMap j hj ≫ mapSecond m := by
  apply pullback.hom_ext <;> simp [mapSecond, Category.assoc, hm]

lemma point_squareMap {V : Scheme.{u}} {v : V ⟶ S'} (a' b' : Over.mk v ⟶ X')
    (a b'₀ : Over.mk (v ≫ b) ⟶ X) (ha : a'.left ≫ j = a.left) (hb : b'.left ≫ j = b'₀.left) :
    point a' b' ≫ squareMap j hj = point a b'₀ := by
  apply pullback.hom_ext
  · rw [Category.assoc, squareMap_fst, pullback.lift_fst_assoc, pullback.lift_fst, ha]
  · rw [Category.assoc, squareMap_snd, pullback.lift_snd_assoc, pullback.lift_snd, hb]

lemma unitFirst_squareMap {G : GroupScheme S} {G' : GroupScheme S'}
    (j : G'.X.left ⟶ G.X.left) (hj : j ≫ G.X.hom = G'.X.hom ≫ b)
    (he : (unitPoint G').left ≫ j = b ≫ (unitPoint G).left) :
    unitFirst G' ≫ squareMap j hj = j ≫ unitFirst G := by
  apply pullback.hom_ext
  · simp [unitFirst, Category.assoc, he, reassoc_of% hj]
  · simp [unitFirst, Category.assoc]

lemma unitSecond_squareMap {G : GroupScheme S} {G' : GroupScheme S'}
    (j : G'.X.left ⟶ G.X.left) (hj : j ≫ G.X.hom = G'.X.hom ≫ b)
    (he : (unitPoint G').left ≫ j = b ≫ (unitPoint G).left) :
    unitSecond G' ≫ squareMap j hj = j ≫ unitSecond G := by
  apply pullback.hom_ext
  · simp [unitSecond, Category.assoc]
  · simp [unitSecond, Category.assoc, he, reassoc_of% hj]

end ProductBaseChange

section Comparison

variable {S : Scheme.{u}} {G : GroupScheme S} {m : G.X ⟶ G.X}

lemma comp_unitFirst_over {U : Over S} (x : U ⟶ G.X) :
    x.left ≫ unitFirst G = point (1 : U ⟶ G.X) x := by
  apply pullback.hom_ext
  · rw [Category.assoc, unitFirst, pullback.lift_fst, point, pullback.lift_fst, ← Category.assoc, x.w]
    rfl
  · simp [unitFirst, Category.assoc]

lemma one_comp_of_unitPoint (hm : unitPoint G ≫ m = unitPoint G) (U : Over S) :
    (1 : U ⟶ G.X) ≫ m = 1 := by
  let d : U ⟶ Over.mk (𝟙 S) := Over.mkIdTerminal.from U
  have hd : d ≫ unitPoint G = 1 := MonObj.comp_one _
  rw [← hd, Category.assoc, hm]

/-- The scalar comparison between a torsion point and the unit, with the
parameter-unit axis providing the frames of the target fibres. -/
def pairingAut (hm : unitPoint G ≫ m = unitPoint G) {U : Over S}
    {B : (square G.X).Modules} (F : (pb (unitFirst G)).obj B ≅ structureModule G.X.left)
    (C : (pb (mapSecond m)).obj B ≅ (pb (mapFirst m)).obj B)
    (v x : U ⟶ G.X) (hv : v ≫ m = 1) (hx : x ≫ m = 1) :
    structureModule U.left ≅ structureModule U.left :=
  (evaluateFrame (1 : U ⟶ G.X).left (comp_unitFirst_over 1) F).symm ≪≫
    compareFibres C (point v 1) (point v x)
      (by rw [point_mapSecond, one_comp_of_unitPoint hm U]) (by rw [point_mapSecond, hx])
      (by rw [point_mapFirst, hv]) (by rw [point_mapFirst, hv]) ≪≫
    evaluateFrame x.left (comp_unitFirst_over x) F

/-- The slice obtained by keeping the parameter point fixed. -/
def slice (v : Over.mk (𝟙 S) ⟶ G.X) : G.X.left ⟶ square G.X :=
  pullback.lift (G.X.hom ≫ v.left) (𝟙 _) (by simp)

lemma comp_slice {U : Over S} (d : U ⟶ Over.mk (𝟙 S)) (v : Over.mk (𝟙 S) ⟶ G.X)
    (x : U ⟶ G.X) : x.left ≫ slice v = point (d ≫ v) x := by
  have hd : d.left = U.hom := by simpa using d.w
  apply pullback.hom_ext <;> simp [slice, Category.assoc, hd, Over.comp_left]

lemma slice_mapSecond (v : Over.mk (𝟙 S) ⟶ G.X) :
    slice v ≫ mapSecond m = m.left ≫ slice v := by
  apply pullback.hom_ext <;> simp [slice, mapSecond, Category.assoc]

lemma slice_mapFirst (v : Over.mk (𝟙 S) ⟶ G.X) (hv : v ≫ m = 1) :
    slice v ≫ mapFirst m = unitFirst G := by
  have h : v.left ≫ m.left = (unitPoint G).left := congrArg Over.Hom.left hv
  apply pullback.hom_ext <;> simp [slice, unitFirst, mapFirst, Category.assoc, h]

/-- The multiplication comparison trivializes the multiplication pullback on
any slice at a torsion parameter. -/
def sliceFrame {B : (square G.X).Modules} (F : (pb (unitFirst G)).obj B ≅ structureModule G.X.left)
    (C : (pb (mapSecond m)).obj B ≅ (pb (mapFirst m)).obj B)
    (v : Over.mk (𝟙 S) ⟶ G.X) (hv : v ≫ m = 1) :
    (pb m.left).obj ((pb (slice v)).obj B) ≅ structureModule G.X.left :=
  compIso m.left (slice v) _ rfl B ≪≫
    transportIso (slice v) (slice_mapSecond v) (slice_mapFirst v hv) C ≪≫ F

lemma pairingAut_eq_equalComposite (hm : unitPoint G ≫ m = unitPoint G)
    {B : (square G.X).Modules} (F : (pb (unitFirst G)).obj B ≅ structureModule G.X.left)
    (C : (pb (mapSecond m)).obj B ≅ (pb (mapFirst m)).obj B)
    (v : Over.mk (𝟙 S) ⟶ G.X) (hv : v ≫ m = 1)
    {U : Over S} (d : U ⟶ Over.mk (𝟙 S)) (x : U ⟶ G.X) (hx : x ≫ m = 1)
    (h : (1 : U ⟶ G.X).left ≫ m.left = x.left ≫ m.left) :
    pairingAut hm F C (d ≫ v) x (by rw [Category.assoc, hv, MonObj.comp_one]) hx =
      equalCompositeUnitAut m.left (1 : U ⟶ G.X).left x.left h (sliceFrame F C v hv) := by
  let e : U ⟶ G.X := 1
  have he : e.left ≫ m.left = e.left := congrArg Over.Hom.left (one_comp_of_unitPoint hm U)
  have hx' : x.left ≫ m.left = e.left := congrArg Over.Hom.left hx
  rw [equalCompositeUnitAut_eq_evaluateFrames _ _ he hx']
  have ev (w : U ⟶ G.X) (hw : w.left ≫ m.left = e.left) :
      evaluateFrame w.left hw (sliceFrame F C v hv) =
      compIso e.left (slice v) (point (d ≫ v) e) (comp_slice d v e) B ≪≫
        transportIso (point (d ≫ v) w)
          (by rw [point_mapSecond, show w ≫ m = e from Over.OverMorphism.ext hw])
          (by rw [point_mapFirst, Category.assoc, hv, MonObj.comp_one]) C ≪≫
        evaluateFrame w.left (comp_unitFirst_over w) F := by
    have hw₀ : w.left ≫ (m.left ≫ slice v) = point (d ≫ v) e := by
      rw [← Category.assoc, hw, comp_slice d v e]
    unfold sliceFrame
    rw [evaluateFrame_compIso _ _ hw (comp_slice d v e) hw₀,
      evaluateFrame_trans _ hw₀ (comp_unitFirst_over w),
      transportIso_iterate_eq w.left (slice v) (comp_slice d v w)]
  rw [ev e he, ev x hx']
  ext1
  simp [pairingAut, compareFibres, e]

lemma pairingAut_eq_equalComposite_section (hm : unitPoint G ≫ m = unitPoint G)
    {B : (square G.X).Modules} (F : (pb (unitFirst G)).obj B ≅ structureModule G.X.left)
    (C : (pb (mapSecond m)).obj B ≅ (pb (mapFirst m)).obj B)
    (v x : Over.mk (𝟙 S) ⟶ G.X) (hv : v ≫ m = 1) (hx : x ≫ m = 1) :
    pairingAut hm F C v x hv hx =
      equalCompositeUnitAut m.left (unitPoint G).left x.left
        (congrArg Over.Hom.left (hm.trans hx.symm)) (sliceFrame F C v hv) := by
  have h := pairingAut_eq_equalComposite hm F C v hv (𝟙 _) x hx
    (congrArg Over.Hom.left (hm.trans hx.symm))
  simpa only [Category.id_comp] using h

end Comparison

section Restriction

variable {S S' : Scheme.{u}} {G : GroupScheme S} {G' : GroupScheme S'}
    {m : G.X ⟶ G.X} {m' : G'.X ⟶ G'.X} {b : S' ⟶ S}

/-- An axis frame restricts using the square for the axis followed by pullback of
the structure module. -/
def restrictAxisFrame {Z Z' : Scheme.{u}} {a : G.X.left ⟶ Z} {a' : G'.X.left ⟶ Z'}
    (j : G'.X.left ⟶ G.X.left) (k : Z' ⟶ Z) (h : a' ≫ k = j ≫ a)
    {B : Z.Modules} (F : (pb a).obj B ≅ structureModule G.X.left) :
    (pb a').obj ((pb k).obj B) ≅ structureModule G'.X.left :=
  squarePullbackIso a a' j k h B ≪≫ (pb j).mapIso F ≪≫ pullbackUnitIso j

/-- Comparing two fibres commutes with changing the base of the product and its frames. -/
lemma pairingAut_square (hm : unitPoint G ≫ m = unitPoint G)
    (hm' : unitPoint G' ≫ m' = unitPoint G')
    (j : G'.X.left ⟶ G.X.left) (hj : j ≫ G.X.hom = G'.X.hom ≫ b)
    (he : (unitPoint G').left ≫ j = b ≫ (unitPoint G).left)
    (hn : m'.left ≫ j = j ≫ m.left)
    {B : (square G.X).Modules} (F : (pb (unitFirst G)).obj B ≅ structureModule G.X.left)
    (C : (pb (mapSecond m)).obj B ≅ (pb (mapFirst m)).obj B)
    {V : Scheme.{u}} {a : V ⟶ S'}
    (v x : Over.mk (a ≫ b) ⟶ G.X) (v' x' : Over.mk a ⟶ G'.X)
    (hv : v ≫ m = 1) (hx : x ≫ m = 1) (hv' : v' ≫ m' = 1) (hx' : x' ≫ m' = 1)
    (hvj : v'.left ≫ j = v.left) (hxj : x'.left ≫ j = x.left) :
    pairingAut hm'
        (restrictAxisFrame j (squareMap j hj) (unitFirst_squareMap j hj he) F)
        (pullbackComparison (squareMap j hj) (squareMap j hj)
          (mapSecond_squareMap j hj hn) (mapFirst_squareMap j hj hn) C) v' x' hv' hx' =
      pairingAut hm F C v x hv hx := by
  let e : Over.mk (a ≫ b) ⟶ G.X := 1
  let e' : Over.mk a ⟶ G'.X := 1
  let k := squareMap j hj
  have hej : e'.left ≫ j = e.left := by
    change (a ≫ (unitPoint G').left) ≫ j = (a ≫ b) ≫ (unitPoint G).left
    rw [Category.assoc, he, Category.assoc]
  have hrw := point_squareMap j hj v' e' v e hvj hej
  have hsw := point_squareMap j hj v' x' v x hvj hxj
  have hr := point_squareMap j hj e' e' e e hej hej
  have hs := point_squareMap j hj e' x' e x hej hxj
  have hF (w' : Over.mk a ⟶ G'.X) (w : Over.mk (a ≫ b) ⟶ G.X)
      (hwj : w'.left ≫ j = w.left) (hw : point e' w' ≫ k = point e w) :
      evaluateFrame w'.left (comp_unitFirst_over w')
          (restrictAxisFrame j k (unitFirst_squareMap j hj he) F) =
        compIso (point e' w') k (point e w) hw B ≪≫ evaluateFrame w.left (comp_unitFirst_over w) F := by
    unfold restrictAxisFrame
    rw [evaluateFrame_square j k (unitFirst_squareMap j hj he) w'.left (comp_unitFirst_over w') hw
      (by rw [hwj, comp_unitFirst_over])]
    congr 1
    exact evaluateFrame_congr hwj _ _ F
  have ha : point v e ≫ mapSecond m = point v e := by
    rw [point_mapSecond, one_comp_of_unitPoint hm]
  have hb : point v x ≫ mapSecond m = point v e := by rw [point_mapSecond, hx]
  have hc : point v e ≫ mapFirst m = point e e := by rw [point_mapFirst, hv]
  have hd : point v x ≫ mapFirst m = point e x := by rw [point_mapFirst, hv]
  have hC := compareFibres_square k k (mapSecond_squareMap j hj hn) (mapFirst_squareMap j hj hn)
    (point v' e') (point v' x')
    (by rw [point_mapSecond, one_comp_of_unitPoint hm']) (by rw [point_mapSecond, hx'])
    (by rw [point_mapFirst, hv']) (by rw [point_mapFirst, hv']) hrw hr hs
    (by rw [hrw, ha]) (by rw [hsw, hb]) (by rw [hrw, hc]) (by rw [hsw, hd]) C
  rw [compareFibres_congr C hrw hsw _ _ _ _ ha hb hc hd] at hC
  have hCh := congrArg Iso.hom hC
  simp only [Iso.trans_hom] at hCh
  have hE := hF e' e hej hr
  have hX := hF x' x hxj hs
  unfold pairingAut
  rw [hE, hX]
  ext1
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% hCh, Iso.inv_hom_id_assoc]

/-- A section over the base, viewed as a point over another scheme mapping to the base. -/
abbrev sectionAlong (b : S' ⟶ S) (x : Over.mk (𝟙 S) ⟶ G.X) :
    Over.mk (𝟙 S' ≫ b) ⟶ G.X :=
  (Over.homMk b (by simp) : Over.mk (𝟙 S' ≫ b) ⟶ Over.mk (𝟙 S)) ≫ x

lemma sectionAlong_torsion {x : Over.mk (𝟙 S) ⟶ G.X} (hm : x ≫ m = 1) :
    sectionAlong b x ≫ m = 1 := by
  rw [sectionAlong, Category.assoc, hm, MonObj.comp_one]

/-- The point comparison evaluated on restricted sections is the pullback of the
comparison over the base. -/
lemma pairingAut_sectionAlong (hm : unitPoint G ≫ m = unitPoint G)
    {B : (square G.X).Modules} (F : (pb (unitFirst G)).obj B ≅ structureModule G.X.left)
    (C : (pb (mapSecond m)).obj B ≅ (pb (mapFirst m)).obj B)
    (v x : Over.mk (𝟙 S) ⟶ G.X) (hv : v ≫ m = 1) (hx : x ≫ m = 1)
    (b : S' ⟶ S) :
    pairingAut hm F C (sectionAlong b v) (sectionAlong b x)
        (sectionAlong_torsion hv) (sectionAlong_torsion hx) =
      structureAutPullback b (pairingAut hm F C v x hv hx) := by
  let d : Over.mk (𝟙 S' ≫ b) ⟶ Over.mk (𝟙 S) := Over.homMk b (by simp)
  have he : b ≫ (unitPoint G).left = (1 : Over.mk (𝟙 S' ≫ b) ⟶ G.X).left :=
    congrArg Over.Hom.left (MonObj.comp_one d)
  have h₁ : (unitPoint G).left ≫ m.left = x.left ≫ m.left :=
    congrArg Over.Hom.left (hm.trans hx.symm)
  have h₂ : (b ≫ (unitPoint G).left) ≫ m.left = (b ≫ x.left) ≫ m.left := by
    rw [Category.assoc, Category.assoc, h₁]
  have h := equalCompositeUnitAut_precomp m.left (unitPoint G).left x.left
    (sliceFrame F C v hv) b h₁ h₂
  rw [pairingAut_eq_equalComposite hm F C v hv d (sectionAlong b x) (sectionAlong_torsion hx)
      (by rw [← he]; exact h₂), pairingAut_eq_equalComposite_section]
  have congrE (a a' : S' ⟶ G.X.left) (e : a = a')
      (ha : a ≫ m.left = (b ≫ x.left) ≫ m.left)
      (ha' : a' ≫ m.left = (b ≫ x.left) ≫ m.left) :
      equalCompositeUnitAut m.left a (b ≫ x.left) ha (sliceFrame F C v hv) =
        equalCompositeUnitAut m.left a' (b ≫ x.left) ha' (sliceFrame F C v hv) := by
    subst a'
    rfl
  exact (congrE _ _ he.symm _ h₂).trans h

end Restriction

end Langlands.GroupScheme.ToricPairing
