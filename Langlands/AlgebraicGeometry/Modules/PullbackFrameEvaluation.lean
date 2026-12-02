import Langlands.AlgebraicGeometry.Modules.PullbackTransport

/-! # Evaluating pullback frames and comparing two fibres -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open Langlands.SchemeModule Langlands.SchemeModule.RigidifiedModule

namespace Langlands.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

local notation "pb" => Scheme.Modules.pullback

variable {U V X Z : Scheme.{u}} {M : Z.Modules}

/-- Evaluate a frame after pullback and identify the composite with the indicated map. -/
def evaluateFrame (a : U ⟶ X) {p : X ⟶ Z} {q : U ⟶ Z} (h : a ≫ p = q)
    (t : (pb p).obj M ≅ structureModule X) : (pb q).obj M ≅ structureModule U :=
  (compIso a p q h M).symm ≪≫ (pb a).mapIso t ≪≫ pullbackUnitIso a

lemma evaluateFrame_congr {a b : U ⟶ X} (hab : a = b) {p : X ⟶ Z} {q : U ⟶ Z}
    (ha : a ≫ p = q) (hb : b ≫ p = q) (F : (pb p).obj M ≅ structureModule X) :
    evaluateFrame a ha F = evaluateFrame b hb F := by
  subst b
  rfl

lemma evaluateFrame_iterate (b : V ⟶ U) (a : U ⟶ X) {p : X ⟶ Z} {q : U ⟶ Z}
    {r : V ⟶ Z} (h : a ≫ p = q) (hb : b ≫ q = r) (hba : (b ≫ a) ≫ p = r)
    (t : (pb p).obj M ≅ structureModule X) :
    evaluateFrame b hb (evaluateFrame a h t) = evaluateFrame (b ≫ a) hba t := by
  have e := compHom_assoc b a p (b ≫ a) q r rfl h hba hb M
  rw [compHom_rfl, ← compIso_hom, ← compIso_hom, ← compIso_hom] at e
  ext1
  simp only [evaluateFrame, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc]
  rw [← cancel_epi ((pb b).map (compIso a p q h M).hom ≫ (compIso b q r hb M).hom),
    Category.assoc, Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id]
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, ← e, Category.assoc,
    Iso.hom_inv_id_assoc]
  have en := (Scheme.Modules.pullbackComp b a).hom.naturality t.hom
  simp only [Functor.comp_map] at en
  rw [← pullbackUnitComposition V U X b a]
  erw [reassoc_of% en]

lemma evaluateFrame_iterate_eq (b : V ⟶ U) (a : U ⟶ X) {ba : V ⟶ X} (ha : b ≫ a = ba)
    {p : X ⟶ Z} {q : U ⟶ Z} {r : V ⟶ Z} (h : a ≫ p = q) (hb : b ≫ q = r)
    (hba : ba ≫ p = r) (t : (pb p).obj M ≅ structureModule X) :
    evaluateFrame b hb (evaluateFrame a h t) = evaluateFrame ba hba t := by
  subst ba
  exact evaluateFrame_iterate b a h hb hba t

/-- The pullback of a line-module isomorphism using the indicated composite maps. -/
def transportIso (a : U ⟶ X) {p q : X ⟶ Z} {p' q' : U ⟶ Z}
    (hp : a ≫ p = p') (hq : a ≫ q = q') (C : (pb p).obj M ≅ (pb q).obj M) :
    (pb p').obj M ≅ (pb q').obj M :=
  (compIso a p p' hp M).symm ≪≫ (pb a).mapIso C ≪≫ compIso a q q' hq M

lemma transportIso_hom (a : U ⟶ X) {p q : X ⟶ Z} {p' q' : U ⟶ Z}
    (hp : a ≫ p = p') (hq : a ≫ q = q') (C : (pb p).obj M ≅ (pb q).obj M) :
    (transportIso a hp hq C).hom = transport a hp hq C.hom := rfl

lemma evaluateFrame_trans (a : U ⟶ X) {p q : X ⟶ Z} {p' q' : U ⟶ Z}
    (hp : a ≫ p = p') (hq : a ≫ q = q') (C : (pb p).obj M ≅ (pb q).obj M)
    (t : (pb q).obj M ≅ structureModule X) :
    evaluateFrame a hp (C ≪≫ t) = transportIso a hp hq C ≪≫ evaluateFrame a hq t := by
  ext1
  simp [evaluateFrame, transportIso]

/-- Evaluating a frame on a composite, with its source already identified as an
iterated pullback, introduces the corresponding composition comparison at the point. -/
lemma evaluateFrame_compIso {Y : Scheme.{u}} (a : U ⟶ X) {p : X ⟶ Y} {q : Y ⟶ Z}
    {r : X ⟶ Z} (hr : p ≫ q = r) {w : U ⟶ Y} (ha : a ≫ p = w)
    {z : U ⟶ Z} (hw : w ≫ q = z) (hz : a ≫ r = z)
    (F : (pb r).obj M ≅ structureModule X) :
    evaluateFrame a ha (compIso p q r hr M ≪≫ F) =
      compIso w q z hw M ≪≫ evaluateFrame a hz F := by
  have e := compHom_assoc a p q w r z ha hr hw hz M
  rw [← compIso_hom, ← compIso_hom, ← compIso_hom, ← compIso_hom] at e
  ext1
  simp only [evaluateFrame, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc]
  rw [← cancel_epi (compIso a p w ha ((pb q).obj M)).hom, Iso.hom_inv_id_assoc,
    reassoc_of% e, Iso.hom_inv_id_assoc]

lemma transportIso_iterate_eq {Y : Scheme.{u}} (a : U ⟶ Y) (j : Y ⟶ X)
    {aj : U ⟶ X} (haj : a ≫ j = aj) {p q : X ⟶ Z} {p' q' : Y ⟶ Z}
    {p'' q'' : U ⟶ Z} (hp : j ≫ p = p') (hq : j ≫ q = q')
    (ha : a ≫ p' = p'') (hb : a ≫ q' = q'') (ha' : aj ≫ p = p'') (hb' : aj ≫ q = q'')
    (C : (pb p).obj M ≅ (pb q).obj M) :
    transportIso a ha hb (transportIso j hp hq C) = transportIso aj ha' hb' C := by
  ext1
  simp only [transportIso_hom]
  exact transport_transport_eq j a haj hp hq ha hb ha' hb' C.hom

/-- A comparison pulled back across the squares for its source and target maps. -/
def pullbackComparison {X' Z' : Scheme.{u}} (j : X' ⟶ X) (k : Z' ⟶ Z)
    {p q : X ⟶ Z} {p' q' : X' ⟶ Z'} (hp : p' ≫ k = j ≫ p) (hq : q' ≫ k = j ≫ q)
    (C : (pb p).obj M ≅ (pb q).obj M) :
    (pb p').obj ((pb k).obj M) ≅ (pb q').obj ((pb k).obj M) :=
  squarePullbackIso p p' j k hp M ≪≫ (pb j).mapIso C ≪≫
    (squarePullbackIso q q' j k hq M).symm

lemma evaluateFrame_square {X' Z' : Scheme.{u}} (j : X' ⟶ X) (k : Z' ⟶ Z)
    {p : X ⟶ Z} {p' : X' ⟶ Z'} (hp : p' ≫ k = j ≫ p) (a : U ⟶ X')
    {w' : U ⟶ Z'} (ha' : a ≫ p' = w') {w : U ⟶ Z} (hw : w' ≫ k = w)
    (ha : (a ≫ j) ≫ p = w) (F : (pb p).obj M ≅ structureModule X) :
    evaluateFrame a ha'
        (squarePullbackIso p p' j k hp M ≪≫ (pb j).mapIso F ≪≫ pullbackUnitIso j) =
      compIso w' k w hw M ≪≫ evaluateFrame (a ≫ j) ha F := by
  subst w'
  have e := squarePullbackIso_comp p p' j k hp M a w ha hw
  rw [← compIso_hom, ← compIso_hom] at e
  have en := (Scheme.Modules.pullbackComp a j).hom.naturality F.hom
  simp only [Functor.comp_map] at en
  ext1
  simp only [evaluateFrame, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc]
  rw [← cancel_epi (compIso a p' (a ≫ p') rfl ((pb k).obj M)).hom,
    Iso.hom_inv_id_assoc, ← pullbackUnitComposition U X' X a j]
  erw [reassoc_of% en]
  have et := (compIso_hom a p' (a ≫ p') rfl ((pb k).obj M)).trans (compHom_rfl a p' _)
  erw [et, ← reassoc_of% e, Iso.hom_inv_id_assoc]

lemma transportIso_square {X' Z' : Scheme.{u}} (j : X' ⟶ X) (k : Z' ⟶ Z)
    {p q : X ⟶ Z} {p' q' : X' ⟶ Z'} (hp : p' ≫ k = j ≫ p) (hq : q' ≫ k = j ≫ q)
    (a : U ⟶ X') {w' z' : U ⟶ Z'} (ha' : a ≫ p' = w') (hb' : a ≫ q' = z')
    {w z : U ⟶ Z} (hw : w' ≫ k = w) (hz : z' ≫ k = z)
    (ha : (a ≫ j) ≫ p = w) (hb : (a ≫ j) ≫ q = z)
    (C : (pb p).obj M ≅ (pb q).obj M) :
    transportIso a ha' hb' (pullbackComparison j k hp hq C) ≪≫ compIso z' k z hz M =
      compIso w' k w hw M ≪≫ transportIso (a ≫ j) ha hb C := by
  subst w' z'
  have ep := squarePullbackIso_comp p p' j k hp M a w ha hw
  have eq := squarePullbackIso_comp q q' j k hq M a z hb hz
  simp only [← compIso_hom] at ep eq
  have en := (Scheme.Modules.pullbackComp a j).hom.naturality C.hom
  simp only [Functor.comp_map] at en
  ext1
  simp only [transportIso, pullbackComparison, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Functor.map_comp, Category.assoc]
  rw [← cancel_epi (compIso a p' (a ≫ p') rfl ((pb k).obj M)).hom,
    Iso.hom_inv_id_assoc]
  have et := (compIso_hom a p' (a ≫ p') rfl ((pb k).obj M)).trans (compHom_rfl a p' _)
  have eu := (compIso_hom a q' (a ≫ q') rfl ((pb k).obj M)).trans (compHom_rfl a q' _)
  rw [et, eu, ← eq, Iso.inv_hom_id_map_assoc, reassoc_of% en]
  rw [← cancel_mono (compIso (a ≫ j) q z hb M).inv]
  simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [← reassoc_of% ep, Iso.hom_inv_id_assoc]

/-- Evaluate two points whose first image agrees, and compare the induced fibres of the
second image. -/
def compareFibres {p q : X ⟶ Z} (C : (pb p).obj M ≅ (pb q).obj M)
    (a b : U ⟶ X) {w r s : U ⟶ Z} (ha : a ≫ p = w) (hb : b ≫ p = w)
    (har : a ≫ q = r) (hbs : b ≫ q = s) : (pb r).obj M ≅ (pb s).obj M :=
  (transportIso a ha har C).symm ≪≫ transportIso b hb hbs C

lemma compareFibres_congr {p q : X ⟶ Z} (C : (pb p).obj M ≅ (pb q).obj M)
    {a b a' b' : U ⟶ X} (ea : a = a') (eb : b = b') {w r s : U ⟶ Z}
    (ha : a ≫ p = w) (hb : b ≫ p = w) (har : a ≫ q = r) (hbs : b ≫ q = s)
    (ha' : a' ≫ p = w) (hb' : b' ≫ p = w) (har' : a' ≫ q = r) (hbs' : b' ≫ q = s) :
    compareFibres C a b ha hb har hbs = compareFibres C a' b' ha' hb' har' hbs' := by
  subst a' b'
  rfl

/-- The fibre comparison for the pulled-back isomorphism identifies with the comparison
at the two composite points. -/
lemma compareFibres_square {X' Z' : Scheme.{u}} (j : X' ⟶ X) (k : Z' ⟶ Z)
    {p q : X ⟶ Z} {p' q' : X' ⟶ Z'} (hp : p' ≫ k = j ≫ p) (hq : q' ≫ k = j ≫ q)
    (a b : U ⟶ X') {w' r' s' : U ⟶ Z'}
    (ha' : a ≫ p' = w') (hb' : b ≫ p' = w') (hr' : a ≫ q' = r') (hs' : b ≫ q' = s')
    {w r s : U ⟶ Z} (hw : w' ≫ k = w) (hr : r' ≫ k = r) (hs : s' ≫ k = s)
    (ha : (a ≫ j) ≫ p = w) (hb : (b ≫ j) ≫ p = w)
    (har : (a ≫ j) ≫ q = r) (hbs : (b ≫ j) ≫ q = s)
    (C : (pb p).obj M ≅ (pb q).obj M) :
    compareFibres (pullbackComparison j k hp hq C) a b ha' hb' hr' hs' ≪≫
        compIso s' k s hs M =
      compIso r' k r hr M ≪≫ compareFibres C (a ≫ j) (b ≫ j) ha hb har hbs := by
  have ea := transportIso_square j k hp hq a ha' hr' hw hr ha har C
  have eb := transportIso_square j k hp hq b hb' hs' hw hs hb hbs C
  have ea' := congrArg Iso.hom ea
  have eb' := congrArg Iso.hom eb
  simp only [Iso.trans_hom] at ea' eb'
  ext1
  simp only [compareFibres, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [eb', ← cancel_epi (transportIso a ha' hr' (pullbackComparison j k hp hq C)).hom,
    Iso.hom_inv_id_assoc, reassoc_of% ea', Iso.hom_inv_id_assoc]

lemma equalCompositeUnitAut_eq_evaluateFrames {p : X ⟶ Z} (a b : U ⟶ X) {w : U ⟶ Z}
    (ha : a ≫ p = w) (hb : b ≫ p = w) (t : (pb p).obj M ≅ structureModule X) :
    equalCompositeUnitAut p a b (ha.trans hb.symm) t =
      (evaluateFrame a ha t).symm ≪≫ evaluateFrame b hb t := by
  have hw : w = b ≫ p := hb.symm
  subst hw
  ext1
  rw [equalCompositeUnitAut_hom, equalCompositeIso_hom_eq_compHom, ← compIso_hom]
  simp [evaluateFrame, compIso, UnitCocycleDescentUniqueness.compIso,
    Scheme.Modules.pullbackCongr]

lemma frameRatio (a : U ⟶ X) {p q : X ⟶ Z} {p' q' : U ⟶ Z}
    (hp : a ≫ p = p') (hq : a ≫ q = q') (C : (pb p).obj M ≅ (pb q).obj M)
    (t : (pb p).obj M ≅ structureModule X) (s : (pb q).obj M ≅ structureModule X) :
    (evaluateFrame a hp t).symm ≪≫ transportIso a hp hq C ≪≫ evaluateFrame a hq s =
      structureAutPullback a (t.symm ≪≫ C ≪≫ s) := by
  ext1
  simp [evaluateFrame, transportIso, structureAutPullback]

/-- Express a comparison pulled back to a chart as an automorphism in its two frames. -/
def chartComparisonAut {Y Y₀ Y₁ : Scheme.{u}} {p q : X ⟶ Z}
    (C : (pb p).obj M ≅ (pb q).obj M) (j : Y ⟶ X)
    (d₀ : Y ⟶ Y₀) (d₁ : Y ⟶ Y₁) {r₀ : Y₀ ⟶ Z} {r₁ : Y₁ ⟶ Z}
    (h₀ : j ≫ p = d₀ ≫ r₀) (h₁ : j ≫ q = d₁ ≫ r₁)
    (F₀ : (pb r₀).obj M ≅ structureModule Y₀) (F₁ : (pb r₁).obj M ≅ structureModule Y₁) :
    structureModule Y ≅ structureModule Y :=
  (evaluateFrame d₀ rfl F₀).symm ≪≫ transportIso j h₀ h₁ C ≪≫ evaluateFrame d₁ rfl F₁

lemma compareFibres_eq_of_chart_ratio {Y Y₀ Y₁ : Scheme.{u}} {p q : X ⟶ Z}
    (C : (pb p).obj M ≅ (pb q).obj M) (j : Y ⟶ X)
    (d₀ : Y ⟶ Y₀) (d₁ : Y ⟶ Y₁) {r₀ : Y₀ ⟶ Z} {r₁ : Y₁ ⟶ Z}
    (h₀ : j ≫ p = d₀ ≫ r₀) (h₁ : j ≫ q = d₁ ≫ r₁)
    (F₀ : (pb r₀).obj M ≅ structureModule Y₀) (F₁ : (pb r₁).obj M ≅ structureModule Y₁)
    (a b c d : U ⟶ Y) (hab : a ≫ d₀ = b ≫ d₀) (hcd : c ≫ d₀ = d ≫ d₀)
    (hac : a ≫ d₁ = c ≫ d₁) (hbd : b ≫ d₁ = d ≫ d₁)
    {a' b' c' d' : U ⟶ X} (ha' : a ≫ j = a') (hb' : b ≫ j = b')
    (hc' : c ≫ j = c') (hd' : d ≫ j = d')
    {w w' r s : U ⟶ Z} (ha : a' ≫ p = w) (hb : b' ≫ p = w)
    (hc : c' ≫ p = w') (hd : d' ≫ p = w')
    (har : a' ≫ q = r) (hbs : b' ≫ q = s) (hcr : c' ≫ q = r) (hds : d' ≫ q = s)
    (h : let v := structureAutScalar (chartComparisonAut C j d₀ d₁ h₀ h₁ F₀ F₁)
      (Units.map a.appTop.hom.toMonoidHom v)⁻¹ * Units.map b.appTop.hom.toMonoidHom v =
        (Units.map c.appTop.hom.toMonoidHom v)⁻¹ * Units.map d.appTop.hom.toMonoidHom v) :
    compareFibres C a' b' ha hb har hbs = compareFibres C c' d' hc hd hcr hds := by
  let D := transportIso j h₀ h₁ C
  let v := chartComparisonAut C j d₀ d₁ h₀ h₁ F₀ F₁
  have comp₀ (x : U ⟶ Y) {y : U ⟶ X} (hy : x ≫ j = y) {z : U ⟶ Z} (hz : y ≫ p = z) :
      (x ≫ d₀) ≫ r₀ = z := by rw [Category.assoc, ← h₀, ← Category.assoc, hy, hz]
  have comp₁ (x : U ⟶ Y) {y : U ⟶ X} (hy : x ≫ j = y) {z : U ⟶ Z} (hz : y ≫ q = z) :
      (x ≫ d₁) ≫ r₁ = z := by rw [Category.assoc, ← h₁, ← Category.assoc, hy, hz]
  have cmp (x : U ⟶ Y) {y : U ⟶ X} (hy : x ≫ j = y)
      {z z' : U ⟶ Z} (hz : y ≫ p = z) (hz' : y ≫ q = z') :
      transportIso y hz hz' C = evaluateFrame (x ≫ d₀) (comp₀ x hy hz) F₀ ≪≫
        structureAutPullback x v ≪≫ (evaluateFrame (x ≫ d₁) (comp₁ x hy hz') F₁).symm := by
    have ex₀ : x ≫ d₀ ≫ r₀ = z := (Category.assoc _ _ _).symm.trans (comp₀ x hy hz)
    have ex₁ : x ≫ d₁ ≫ r₁ = z' := (Category.assoc _ _ _).symm.trans (comp₁ x hy hz')
    have e := frameRatio x ex₀ ex₁ D (evaluateFrame d₀ rfl F₀) (evaluateFrame d₁ rfl F₁)
    rw [evaluateFrame_iterate x d₀ rfl ex₀ (comp₀ x hy hz) F₀,
      evaluateFrame_iterate x d₁ rfl ex₁ (comp₁ x hy hz') F₁,
      transportIso_iterate_eq x j hy h₀ h₁ ex₀ ex₁ hz hz' C] at e
    rw [← show _ = structureAutPullback x v from e]
    ext1
    simp
  have e₀ : evaluateFrame (a ≫ d₀) (comp₀ a ha' ha) F₀ =
      evaluateFrame (b ≫ d₀) (comp₀ b hb' hb) F₀ := by
    exact evaluateFrame_congr hab _ _ F₀
  have e₀' : evaluateFrame (c ≫ d₀) (comp₀ c hc' hc) F₀ =
      evaluateFrame (d ≫ d₀) (comp₀ d hd' hd) F₀ := by
    exact evaluateFrame_congr hcd _ _ F₀
  have e₁ : evaluateFrame (a ≫ d₁) (comp₁ a ha' har) F₁ =
      evaluateFrame (c ≫ d₁) (comp₁ c hc' hcr) F₁ := by
    exact evaluateFrame_congr hac _ _ F₁
  have e₁' : evaluateFrame (b ≫ d₁) (comp₁ b hb' hbs) F₁ =
      evaluateFrame (d ≫ d₁) (comp₁ d hd' hds) F₁ := by
    exact evaluateFrame_congr hbd _ _ F₁
  have e : (structureAutPullback a v).symm ≪≫ structureAutPullback b v =
      (structureAutPullback c v).symm ≪≫ structureAutPullback d v := by
    apply structureAutScalar_injective
    simpa only [structureAutScalar_trans, structureAutScalar_symm, structureAutScalar_pullback]
      using h
  rw [compareFibres, compareFibres, cmp a ha' ha har, cmp b hb' hb hbs,
    cmp c hc' hc hcr, cmp d hd' hd hds, e₀, e₀', e₁, e₁']
  ext1
  simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, Category.assoc,
    Iso.inv_hom_id_assoc]
  have eh := congrArg Iso.hom e
  simp only [Iso.trans_hom, Iso.symm_hom] at eh
  rw [reassoc_of% eh]

end Langlands.Scheme.Modules
