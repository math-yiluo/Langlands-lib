import Langlands.Ngo.Hitchin.PicardFamilyChart
import Langlands.Ngo.Hitchin.PicardFamilyComponentsProof

/-! # Restriction of Picard families to an étale chart -/

noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.Geometry.EtalePullback
open Langlands.AlgebraicGeometry.EtaleFamilyComponents

universe u

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace PicardFamily

section Charts

variable {Y Z : Scheme.{u}} (f : Y ⟶ Z) [Etale f] (V : Y.Etale)
  {H : Geometric Y → AddCommGrpCat.{u+1}} {K : Geometric Z → AddCommGrpCat.{u+1}}

/-- A lift on the composite test determines its own geometric point on the chart. -/
private theorem lift_induction
    (P : ∀ q : Geometric Z, (Scheme.pointSmallEtale q.s).fiber.obj ((siteMap f).obj V) → Prop)
    (h : ∀ (p : Geometric Y) (t : (Scheme.pointSmallEtale p.s).fiber.obj V),
      P (p.map f) ((Over.map f).map t)) : ∀ q t, P q t := by
  rintro @⟨L, inst, hc, s⟩ t
  suffices ∀ (r : Spec (CommRingCat.of L) ⟶ Z) (l : Spec (CommRingCat.of L) ⟶ V.left)
      (w : l ≫ V.hom ≫ f = r), P ⟨L, r⟩ (Over.homMk l w) from
    this s t.left (Over.w t)
  intro r l w
  have e : (l ≫ V.hom) ≫ f = r := (Category.assoc _ _ _).trans w
  subst r
  exact h ⟨L, l ≫ V.hom⟩ (Over.homMk l rfl)

private theorem chart_bijective : Function.Bijective (chartValues (A := K) f V) := by
  constructor
  · intro a b h
    apply funext
    intro p
    apply funext
    exact lift_induction f V (fun q t => a q t = b q t)
      (fun q t => congrFun (congrFun h q) t) p
  · intro b
    let a : Values K ((siteMap f).obj V) := fun q t => by
      let p : Geometric Y := { K := q.K, s := t.left ≫ V.hom }
      have e : p.map f = q := congrArg (fun r => (⟨q.K, r⟩ : Geometric Z))
        ((Category.assoc _ _ _).trans (Over.w t))
      exact e ▸ b p (Over.homMk t.left rfl)
    refine ⟨a, ?_⟩
    funext p t
    rcases p with @⟨L, inst, hc, s⟩
    suffices ∀ (r : Spec (CommRingCat.of L) ⟶ Y) (l : Spec (CommRingCat.of L) ⟶ V.left)
        (w : l ≫ V.hom = r), chartValues f V a ⟨L, r⟩ (Over.homMk l w) =
          b ⟨L, r⟩ (Over.homMk l w) from this s t.left (Over.w t)
    intro r l w
    subst r
    rfl

variable {f} (e : ChartEquivs f H K)

private def translateValues : Values H V ≃ Values (K ∘ Geometric.map f) V where
  toFun a p t := e p (a p t)
  invFun a p t := (e p).symm (a p t)
  left_inv a := by funext p t; exact (e p).symm_apply_apply _
  right_inv a := by funext p t; exact (e p).apply_symm_apply _

variable {R : ∀ V, Set (Values H V)} {T : ∀ U, Set (Values K U)}
  (hs : Stable T)
  (h : ∀ W, translateValues W e '' R W = chartValues f W '' T ((siteMap f).obj W))

include h in
private theorem restrict_mem {b : Values H V} {a : Values K ((siteMap f).obj V)}
    (hab : translateValues V e b = chartValues f V a) {W : Y.Etale} (g : W ⟶ V) :
    restrict g b ∈ R W ↔ restrict ((siteMap f).map g) a ∈ T ((siteMap f).obj W) := by
  have eq : translateValues W e (restrict g b) =
      chartValues f W (restrict ((siteMap f).map g) a) :=
    congrArg (restrict g) hab
  rw [← (translateValues W e).injective.mem_set_image, h W, eq,
    (chart_bijective f W).1.mem_set_image]

include hs h in
private theorem locally_iff {b : Values H V} {a : Values K ((siteMap f).obj V)}
    (hab : translateValues V e b = chartValues f V a) :
    b ∈ locally R V ↔ a ∈ locally T ((siteMap f).obj V) := by
  constructor
  · intro hb
    apply lift_induction f V
    intro p t
    obtain ⟨W, g, z, rfl, hz⟩ := hb p t
    exact ⟨(siteMap f).obj W, (siteMap f).map g, (Over.map f).map z, rfl,
      (restrict_mem V e h hab g).mp hz⟩
  · intro ha p t
    obtain ⟨U, g, z, he, hz⟩ := ha (p.map f) ((Over.map f).map t)
    let W : Y.Etale := MorphismProperty.Over.mk ⊤ (g.left ≫ V.hom) inferInstance
    let u : W ⟶ V := MorphismProperty.Over.homMk g.left
    have hz' : z.left ≫ g.left = t.left := congrArg Over.Hom.left he
    let z' : Over.mk p.s ⟶ (Scheme.Etale.forget Y).obj W := Over.homMk z.left (by
      change z.left ≫ g.left ≫ V.hom = p.s
      rw [← Category.assoc, hz']; exact Over.w t)
    refine ⟨W, u, z', Over.OverMorphism.ext hz', (restrict_mem V e h hab u).mpr ?_⟩
    let i : (siteMap f).obj W ⟶ U := MorphismProperty.Over.homMk (𝟙 U.left)
      ((Category.id_comp U.hom).trans (g.w.symm.trans (Category.assoc _ _ _).symm))
    have hg : (siteMap f).map u = i ≫ g :=
      MorphismProperty.Over.Hom.ext (Category.id_comp g.left).symm
    rw [hg]
    exact hs i hz

include hs h in
private theorem locally_image : translateValues V e '' locally R V =
    chartValues f V '' locally T ((siteMap f).obj V) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨b, hb, rfl⟩
    obtain ⟨a, ha⟩ := (chart_bijective f V).2 (translateValues V e b)
    exact ⟨a, (locally_iff V e hs h ha.symm).mp hb, ha⟩
  · rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb⟩ := (translateValues V e).surjective (chartValues f V a)
    exact ⟨b, (locally_iff V e hs h hb).mpr ha, hb⟩

include hs h in
private theorem represents_iff {G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u}}
    (d : StalkEquivs G H) :
    RepresentsFamilies R d ↔ RepresentsOn T f (G := G) (chartStalks d e) := by
  apply forall_congr'
  intro W
  change _ ↔ Function.Injective (translateValues W e ∘ values d W) ∧
    Set.range (translateValues W e ∘ values d W) = _
  rw [Set.range_comp, ← locally_image W e hs h,
    (Set.image_injective.mpr (translateValues W e).injective).eq_iff]
  exact and_congr_left' ⟨(translateValues W e).injective.comp, Function.Injective.of_comp⟩

end Charts

variable {B : Scheme.{u}} (X : Over B) {A S : Over B} {C : Over X.left}
  (J : CommGroupScheme C.left) (a : Parameter X C A) (c : Parameter X C S) (f : S ⟶ A)
  (h : (Over.pullback X.hom).map f ≫ a = c)

/-- Keep the ground morphism together with the parameter on its curve. -/
private abbrev Index (C : Over X.left) (D : Scheme.{u}) :=
  Σ s : D ⟶ B, Parameter X C (Over.mk s)

private def index (T : Over A.left) : Index X C T.left :=
  ⟨T.hom ≫ A.hom, testParameter X a T⟩

private theorem index_eq_of_left {D : Scheme.{u}} {s t : D ⟶ B}
    (i : Over.mk s ⟶ A) (j : Over.mk t ⟶ A) (w : i.left = j.left) :
    (⟨s, (Over.pullback X.hom).map i ≫ a⟩ : Index X C D) =
      ⟨t, (Over.pullback X.hom).map j ≫ a⟩ := by
  have e : s = t := (Over.w i).symm.trans ((congrArg (· ≫ A.hom) w).trans (Over.w j))
  subst t
  cases Over.OverMorphism.ext w
  rfl

include h in
private theorem index_eq (T : Over S.left) :
    index X c T = index X a ((Over.map f.left).obj T) := by
  subst c
  unfold index testParameter
  rw [← Category.assoc, ← Functor.map_comp]
  exact index_eq_of_left X a (testProjection S T ≫ f)
    (testProjection A ((Over.map f.left).obj T)) rfl

private def componentGroup [Smooth J.X.hom] {L : Type u} [Field L]
    (d : Index X C (Spec (CommRingCat.of L))) (hd : IsAffineHom (centralizer X J d.2).X.hom) :
    AddCommGrpCat.{u+1} := by
  letI := centralizer_smooth X J d.2
  exact AddCommGrpCat.of (picardComponents (Over.mk (projection X (Over.mk d.1)))
    (centralizer X J d.2))

private theorem group_eq [Smooth J.X.hom] {L : Type u} [Field L]
    {d d' : Index X C (Spec (CommRingCat.of L))} (wd : d = d')
    (hd : IsAffineHom (centralizer X J d.2).X.hom)
    (hd' : IsAffineHom (centralizer X J d'.2).X.hom) :
    componentGroup X J d hd = componentGroup X J d' hd' := by
  subst d'
  rfl

private theorem unique_of_eq {Y Z : Scheme.{u}} {g : Y ⟶ Z}
    {H : Geometric Y → AddCommGrpCat.{u+1}} {K : Geometric Z → AddCommGrpCat.{u+1}}
    (w : ∀ p, H p = K (p.map g)) :
    ∃! e : ChartEquivs g H K, ∀ p z, HEq z (e p z) := by
  have aux (M N : AddCommGrpCat.{u+1}) (hw : M = N) : ∃ e : M ≃+ N, ∀ z, HEq z (e z) := by
    subst N
    exact ⟨AddEquiv.refl _, fun _ => HEq.rfl⟩
  choose e he using fun p => aux _ _ (w p)
  refine ⟨e, he, ?_⟩
  intro e' he'
  funext p
  exact AddEquiv.ext fun z => eq_of_heq ((he' p z).symm.trans (he p z))

private abbrev torsors {D : Scheme.{u}} (i : Index X C D) :=
  FppfTorsor.Fiber J.toGrp (Over.mk i.2.left)

/-- Transport both test parameters. The two arrows over the coefficient scheme
are the maps on curves induced by the same geometric lift. -/
private theorem class_heq {L : Type u} [Field L] {D : Scheme.{u}}
    {d d' : Index X C (Spec (CommRingCat.of L))} {i i' : Index X C D}
    (hd : d = d') (hi : i = i')
    (r : Over.mk d.1 ⟶ Over.mk i.1) (r' : Over.mk d'.1 ⟶ Over.mk i'.1)
    (hr : r.left = r'.left)
    (m : Over.mk d.2.left ⟶ Over.mk i.2.left) (m' : Over.mk d'.2.left ⟶ Over.mk i'.2.left)
    (hm : m.left = ((Over.pullback X.hom).map r).left)
    (hm' : m'.left = ((Over.pullback X.hom).map r').left)
    (P : torsors X J i) (P' : torsors X J i') (hp : HEq P P') :
    HEq (picardClass (Over.mk (projection X (Over.mk d.1))) (centralizer X J d.2)
      ((FppfTorsor.reindex J.toGrp m).obj P))
      (picardClass (Over.mk (projection X (Over.mk d'.1))) (centralizer X J d'.2)
        ((FppfTorsor.reindex J.toGrp m').obj P')) := by
  subst d' i'
  cases Over.OverMorphism.ext hr
  cases Over.OverMorphism.ext (hm.trans hm'.symm)
  cases eq_of_heq hp
  rfl

include h in
private theorem torsor_eq (T : Over S.left) :
    picardTest X J c T = picardTest X J a ((Over.map f.left).obj T) := by
  have w : (parameterTests X c).obj T = (parameterTests X a).obj ((Over.map f.left).obj T) :=
    congrArg (fun i : Index X C T.left => Over.mk i.2.left) (index_eq X a c f h T)
  exact congrArg (FppfTorsor.Fiber J.toGrp) w

variable [Smooth J.X.hom] (ha : GeometricCentralizersAffine X J a)
  (hc : GeometricCentralizersAffine X J c)

include h in
private theorem unique_equivs : ∃! e, IsPicardChartEquiv X J a c f ha hc e := by
  apply unique_of_eq (g := f.left) (H := geometricPicardGroup X J c hc)
    (K := geometricPicardGroup X J a ha)
  intro p
  exact group_eq X J (L := p.K) (index_eq X a c f h (Over.mk p.s)) (hc p) (ha (p.map f.left))

variable [Etale f.left]
  (e : ChartEquivs f.left (geometricPicardGroup X J c hc) (geometricPicardGroup X J a ha))
  (he : IsPicardChartEquiv X J a c f ha hc e) (V : S.left.Etale)

include h he in
private theorem values_eq
    (P : picardTest X J c ((Scheme.Etale.forget S.left).obj V))
    (P' : picardTest X J a ((Scheme.Etale.forget A.left).obj ((siteMap f.left).obj V)))
    (hp : HEq P P') :
    translateValues V e (picardValues X J c hc V P) =
      chartValues f.left V (picardValues X J a ha ((siteMap f.left).obj V) P') := by
  funext p t
  apply eq_of_heq
  refine (he p (picardValues X J c hc V P p t)).symm.trans ?_
  exact class_heq X J (L := p.K) (D := V.left)
    (index_eq X a c f h (Over.mk p.s)) (index_eq X a c f h ((Scheme.Etale.forget S.left).obj V))
    ((Over.map S.hom).map t) ((Over.map A.hom).map ((Over.map f.left).map t)) rfl
    ((parameterTests X c).map t) ((parameterTests X a).map ((Over.map f.left).map t))
    rfl rfl P P' hp

include h he in
private theorem families_eq :
    translateValues V e '' picardFamilies X J c hc V =
      chartValues f.left V '' picardFamilies X J a ha ((siteMap f.left).obj V) := by
  have w := torsor_eq X J a c f h ((Scheme.Etale.forget S.left).obj V)
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨P, rfl⟩, rfl⟩
    exact ⟨_, ⟨cast w P, rfl⟩, (values_eq X J a c f h ha hc e he V P _ (cast_heq w P).symm).symm⟩
  · rintro _ ⟨_, ⟨P, rfl⟩, rfl⟩
    exact ⟨_, ⟨cast w.symm P, rfl⟩, values_eq X J a c f h ha hc e he V _ P (cast_heq w.symm P)⟩

end PicardFamily

open PicardFamily

/-- Geometric Picard classes, torsor assignments and their local realizations
agree after restriction to an étale parameter chart. -/
theorem picardFamilyChart : PicardFamilyChartStatement.{u} := by
  intro B X A S C J _ a c f _ h ha hc
  have hs := stable X J a ha
  refine ⟨hs, unique_equivs X J a c f h ha hc, ?_⟩
  intro e he
  have hv := families_eq X J a c f h ha hc e he
  exact ⟨hv, fun _ d => represents_iff e hs hv d⟩

end Langlands.Ngo.Hitchin
