import Langlands.Ngo.Hitchin.RegularPicardExtension
import Langlands.Ngo.Hitchin.RegularPicardSheavesProof
import Langlands.Ngo.Hitchin.PointedPicardExtensionProof
import Langlands.Ngo.Hitchin.PicardExtension
import Langlands.Ngo.Hitchin.PointedAnisotropicProof
import Langlands.AlgebraicGeometry.LangWeil.SpaceFamily.FieldPoints

/-! # Extension of Picard components by descent on the regular base -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.AlgebraicGeometry.EtaleFamilyComponents
open Langlands.AlgebraicGeometry.EtaleRelationQuotient (sheaf germ)
open Langlands.Geometry.EtalePullback (siteMap restriction)

universe u v w d e

namespace Langlands.Ngo.Hitchin
namespace RegularExtension

section Descent

variable {Z Y : Scheme.{u}} {A B : Geometric Z → AddCommGrpCat.{u+1}}
  {F G : Sheaf Z.smallEtaleTopology AddCommGrpCat.{u}}
  {U V : Z.Etale} {R : ∀ U, Set (Values B U)}

/-- A lift on the composite test already determines its point on the chart. -/
private theorem chart_injective (f : Y ⟶ Z) [Etale f] (V : Y.Etale) :
    Function.Injective (chartValues (A := A) f V) := by
  intro a b h
  funext p t
  obtain ⟨K, s⟩ := p
  let l : Spec (CommRingCat.of K) ⟶ V.left := t.left
  have ht : l ≫ V.hom ≫ f = s := Over.w t
  let q : Geometric Y := ⟨K, l ≫ V.hom⟩
  let z : (Scheme.pointSmallEtale q.s).fiber.obj V := Over.homMk l rfl
  have aux (r : Spec (CommRingCat.of K) ⟶ Z) (hr : (l ≫ V.hom) ≫ f = r)
      (w : (Scheme.pointSmallEtale r).fiber.obj ((siteMap f).obj V)) (hw : w.left = l) :
      a ⟨K, r⟩ w = b ⟨K, r⟩ w := by
    subst r
    have : w = (Over.map f).map z := Over.OverMorphism.ext hw
    rw [this]
    exact congrFun (congrFun h q) z
  exact aux s ((Category.assoc _ _ _).trans ht) t rfl

private theorem values_restrict (d : StalkEquivs F A) (f : V ⟶ U) (s : F.obj.obj (op U)) :
    values d V (F.obj.map f.op s) = restrict f (values d U s) := by
  funext p t
  exact congrArg (d p) ((Scheme.pointSmallEtale p.s).toPresheafFiber_w_apply f t F.obj s)

/-- Refine a geometric lift by the pullback of a chart through its base point. -/
private theorem refine_lift (f : Y ⟶ Z) [Etale f] (p : Geometric Z)
    (t : (Scheme.pointSmallEtale p.s).fiber.obj U)
    (hp : p.s (IsLocalRing.closedPoint p.K) ∈ Set.range f) :
    ∃ (V : Y.Etale) (a : (siteMap f).obj V ⟶ U)
      (z : (Scheme.pointSmallEtale p.s).fiber.obj ((siteMap f).obj V)),
      (Scheme.pointSmallEtale p.s).fiber.map a z = t := by
  open Limits in
    obtain ⟨l, hl⟩ := Langlands.AlgebraicGeometry.LangWeil.SpaceFamily.exists_lift_of_mem_range
      f (Ω := p.K) p.s hp
    let V := Scheme.Etale.mk (pullback.snd U.hom f)
    let a : (siteMap f).obj V ⟶ U := MorphismProperty.Over.homMk (pullback.fst U.hom f)
      pullback.condition
    let w := pullback.lift t.left l ((Over.w t).trans hl.symm)
    have hw : w ≫ pullback.fst U.hom f = t.left := pullback.lift_fst _ _ _
    refine ⟨V, a, Over.homMk w ?_, Over.OverMorphism.ext hw⟩
    change w ≫ pullback.snd U.hom f ≫ f = p.s
    exact (Category.assoc w (pullback.snd U.hom f) f).symm.trans
      ((congrArg (· ≫ f) (pullback.lift_snd _ _ _)).trans hl)

variable {ι : Type*} (Y : ι → Scheme.{u}) (f : ∀ i, Y i ⟶ Z) (het : ∀ i, Etale (f i))
  (cover : ∀ y : Z, ∃ i, y ∈ Set.range (f i))

include cover het in
/-- The restrictions to a covering family jointly detect equality. -/
private theorem detect {α β : F ⟶ G} (h : ∀ i, letI := het i
    (restriction (f i) _).map α = (restriction (f i) _).map β) : α = β := by
  open Limits in
    apply Sheaf.hom_ext
    apply NatTrans.ext
    funext W
    apply ConcreteCategory.hom_ext
    intro s
    let U := W.unop
    let : ∀ i, Etale (f i) := het
    let V := fun i => Scheme.Etale.mk (pullback.snd U.hom (f i))
    let a : ∀ i, (siteMap (f i)).obj (V i) ⟶ U := fun i =>
      MorphismProperty.Over.homMk (pullback.fst U.hom (f i)) pullback.condition
    have hs : Presieve.IsSheafFor (G.obj ⋙ forget AddCommGrpCat) (Presieve.ofArrows _ a) := by
      rw [Presieve.isSheafFor_iff_generate]
      apply (isSheaf_iff_isSheaf_of_type _ _).mp
        (((sheafCompose Z.smallEtaleTopology (forget AddCommGrpCat.{u})).obj G).property)
      apply (Scheme.ofArrows_mem_smallEtaleTopology_iff a).mpr
      ext x
      obtain ⟨i, y, hy⟩ := cover (U.hom x)
      obtain ⟨z, hz, _⟩ := Scheme.Pullback.exists_preimage_pullback
        (f := U.hom) (g := f i) x y hy.symm
      exact iff_of_true (Set.mem_iUnion.mpr ⟨i, z, hz⟩) (Set.mem_univ x)
    apply hs.isSeparatedFor.ext
    rintro D b ⟨i⟩
    have hi : α.hom.app (op ((siteMap (f i)).obj (V i))) =
        β.hom.app (op ((siteMap (f i)).obj (V i))) :=
      congrArg (fun m => m.hom.app (op (V i))) (h i)
    change (α.hom.app (op U) ≫ G.obj.map (a i).op) s =
      (β.hom.app (op U) ≫ G.obj.map (a i).op) s
    rw [← α.hom.naturality, ← β.hom.naturality, hi]

variable {d : StalkEquivs F A} {e : StalkEquivs G B}
  (h : GeometricComponentHom A B)

/-- A prescribed additive action on values that preserves sections gives a morphism. -/
private theorem assemble (he : RepresentsFamilies R e)
    (existsSection : ∀ (U : Z.Etale) (s : F.obj.obj (op U)),
      (fun p t => h p (values d U s p t)) ∈ Set.range (values e U)) :
    ∃! g : F ⟶ G, ∀ (U : Z.Etale) (s : F.obj.obj (op U)) p t,
      values e U (g.hom.app (op U) s) p t = h p (values d U s p t) := by
  choose b hb using existsSection
  let m (U : Z.Etale) : F.obj.obj (op U) ⟶ G.obj.obj (op U) :=
    AddCommGrpCat.ofHom {
      toFun := b U
      map_zero' := by
        apply (he U).1
        rw [hb, map_zero, map_zero]
        funext p t
        exact map_zero (h p)
      map_add' := by
        intro x y
        apply (he U).1
        rw [hb, map_add, map_add, hb, hb]
        funext p t
        exact map_add (h p) _ _ }
  have nat : ∀ {U V : Z.Etaleᵒᵖ} (f : U ⟶ V),
      F.obj.map f ≫ m V.unop = m U.unop ≫ G.obj.map f := by
    intro U V f
    apply ConcreteCategory.hom_ext
    intro s
    apply (he V.unop).1
    change values e _ (b V.unop (F.obj.map f.unop.op s)) =
      values e _ (G.obj.map f.unop.op (b U.unop s))
    rw [hb, values_restrict, values_restrict, hb]
    rfl
  let g : F ⟶ G := ⟨⟨fun U => m U.unop, @nat⟩⟩
  refine ⟨g, fun U s p t => congrFun (congrFun (hb U s) p) t, ?_⟩
  intro g' hg'
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro s
  apply (he U.unop).1
  exact (funext fun p => funext fun t => hg' U.unop s p t).trans (hb U.unop s).symm

include cover in
/-- Descend a family of epimorphisms with the same prescribed action on geometric values. -/
private theorem descend (he : RepresentsFamilies R e)
    (k : ∀ i, letI := het i
      (restriction (f i) _).obj F ⟶ (restriction (f i) _).obj G)
    (hk : ∀ i, letI := het i
      Epi (k i) ∧ ∀ (V : (Y i).Etale) (s : F.obj.obj (op ((siteMap (f i)).obj V))) p t,
        values e _ ((k i).hom.app (op V) s) p t = h p (values d _ s p t)) :
    (∃! g : F ⟶ G, ∀ (U : Z.Etale) (s : F.obj.obj (op U)) p t,
      values e U (g.hom.app (op U) s) p t = h p (values d U s p t)) ∧
    ∀ g : F ⟶ G, (∀ (U : Z.Etale) (s : F.obj.obj (op U)) p t,
      values e U (g.hom.app (op U) s) p t = h p (values d U s p t)) →
      Epi g ∧ ∀ i, letI := het i
        (restriction (f i) _).map g = k i := by
  let : ∀ i, Etale (f i) := het
  constructor
  · apply assemble h he
    intro U s
    rw [(he U).2]
    intro p t
    obtain ⟨i, hi⟩ := cover (p.s (IsLocalRing.closedPoint p.K))
    obtain ⟨V, a, z, hz⟩ := refine_lift (f i) p t hi
    let W := (siteMap (f i)).obj V
    let b := (k i).hom.app (op V) (F.obj.map a.op s)
    have hb : values e W b = restrict a (fun r w => h r (values d U s r w)) := by
      funext r w
      exact ((hk i).2 V (F.obj.map a.op s) r w).trans
        (congrArg (h r) (congrFun (congrFun (values_restrict d a s) r) w))
    have hl : values e W b ∈ locally R W := by
      rw [← (he W).2]
      exact ⟨b, rfl⟩
    obtain ⟨D, u, v, hv, hu⟩ := hl p z
    refine ⟨D, u ≫ a, v, ?_, ?_⟩
    · rw [Functor.map_comp]
      exact (congrArg ((Scheme.pointSmallEtale p.s).fiber.map a) hv).trans hz
    · rw [hb] at hu
      have comp (c : Values B U) : restrict (u ≫ a) c = restrict u (restrict a c) := by
        funext r w
        unfold restrict
        rw [Functor.map_comp]
        rfl
      rwa [comp]
  · intro g hg
    have eq (i : ι) : (restriction (f i) _).map g = k i := by
      apply Sheaf.hom_ext
      apply NatTrans.ext
      funext V
      apply ConcreteCategory.hom_ext
      intro s
      apply (he ((siteMap (f i)).obj V.unop)).1
      funext p t
      exact (hg _ s p t).trans ((hk i).2 V.unop s p t).symm
    refine ⟨⟨?_⟩, eq⟩
    intro H α β hab
    apply detect Y f het cover
    intro i
    have : Epi (k i) := (hk i).1
    apply (cancel_epi (k i)).mp
    rw [← eq, ← Functor.map_comp, ← Functor.map_comp, hab]

end Descent

section GeometricExtension

variable {B : Scheme.{u}} {X A S : Over B} {C : Over X.left}
  {J J' : CommGroupScheme C.left} [Smooth J.X.hom] [Smooth J'.X.hom] (i : J' ⟶ J)
  {a : Parameter X C A} {c : Parameter X C S}

/-- Compute on one curve, keeping its map to the ground scheme explicit. -/
private def onCurve {K : Type u} [Field K] {b : Spec (CommRingCat.of K) ⟶ B}
    (r : Parameter X C (Over.mk b))
    (h' : IsAffineHom (centralizer X J' r).X.hom) (h : IsAffineHom (centralizer X J r).X.hom) :=
  letI := centralizer_smooth X J' r
  letI := centralizer_smooth X J r
  picardComponentsMap (Over.mk (projection X (Over.mk b)))
    ((CommGroupScheme.baseChange r.left).map i)

private def extension (h' : GeometricCentralizersAffine X J' a)
    (h : GeometricCentralizersAffine X J a) :
    GeometricComponentHom (geometricPicardGroup X J' a h') (geometricPicardGroup X J a h) :=
  fun p => onCurve i (testParameter X a (Over.mk p.s)) (h' p) (h p)

private theorem isExtension (h' : GeometricCentralizersAffine X J' a)
    (h : GeometricCentralizersAffine X J a) :
    IsPicardExtensionMap i a h' h (extension i h' h) := by
  intro p U Y H' H j F'
  have : IsAffineHom H'.X.hom := h' p
  have : IsAffineHom H.X.hom := h p
  have : Smooth H'.X.hom := centralizer_smooth X J' (testParameter X a U)
  have : Smooth H.X.hom := centralizer_smooth X J (testParameter X a U)
  exact ⟨FppfTorsor.Along.exists_extension FppfTorsor.twistedTorsorStatement
    (CommGroupScheme.groupHom j) F',
    fun _ α => picardComponentsMap_class Y j α⟩

/-- The action on torsor classes fixes the action on every section. -/
private theorem extension_iff (F' : PicardComponentSheaf X J' a) (F : PicardComponentSheaf X J a)
    (g : F'.obj ⟶ F.obj) :
    PicardComponentSheaf.IsExtension i F' F g ↔
      ∀ (U : A.left.Etale) (s : F'.obj.obj.obj (op U)) p t,
        values F.stalks U (g.hom.app (op U) s) p t =
          extension i F'.affine F.affine p (values F'.stalks U s p t) := by
  have h := isExtension i F'.affine F.affine
  refine ⟨?_, fun hg => ⟨_, h, hg⟩⟩
  rintro ⟨m, hm, hg⟩ U s p t
  rw [hg]
  obtain ⟨P, hP⟩ := picardClass_surjective (testCurve X A (Over.mk p.s))
    (testCentralizer X J' a (Over.mk p.s)) (values F'.stalks U s p t)
  obtain ⟨Q, ⟨α⟩⟩ := (hm p P).1
  rw [← hP]
  exact ((hm p P).2 Q α).trans ((h p P).2 Q α).symm

/-- Transport extension along equal base maps and equal specialized parameters. -/
private theorem onCurve_heq {K : Type u} [Field K] {b b' : Spec (CommRingCat.of K) ⟶ B}
    {r : Parameter X C (Over.mk b)} {r' : Parameter X C (Over.mk b')}
    (hb : b = b') (hr : HEq r r')
    (h₁ : IsAffineHom (centralizer X J' r).X.hom) (h₂ : IsAffineHom (centralizer X J r).X.hom)
    (h₃ : IsAffineHom (centralizer X J' r').X.hom) (h₄ : IsAffineHom (centralizer X J r').X.hom)
    (z : picardComponents (Over.mk (projection X (Over.mk b))) (centralizer X J' r))
    (z' : picardComponents (Over.mk (projection X (Over.mk b'))) (centralizer X J' r'))
    (hz : HEq z z') : HEq (onCurve i r h₁ h₂ z) (onCurve i r' h₃ h₄ z') := by
  subst b'
  cases eq_of_heq hr
  cases eq_of_heq hz
  rfl

private theorem test_heq (f : S ⟶ A) (hf : (Over.pullback X.hom).map f ≫ a = c)
    (p : Geometric S.left) :
    HEq (testParameter X c (Over.mk p.s)) (testParameter X a (Over.mk (p.map f.left).s)) := by
  have aux (b : Spec (CommRingCat.of p.K) ⟶ B) (hb : (p.s ≫ f.left) ≫ A.hom = b) :
      HEq ((Over.pullback X.hom).map
          (Over.homMk (p.s ≫ f.left) hb : Over.mk b ⟶ A) ≫ a)
        (testParameter X a (Over.mk (p.map f.left).s)) := by
    subst b
    rfl
  have hb : (p.s ≫ f.left) ≫ A.hom = p.s ≫ S.hom := by rw [Category.assoc, Over.w]
  apply HEq.trans _ (aux _ hb)
  apply heq_of_eq
  change (Over.pullback X.hom).map (testProjection S (Over.mk p.s)) ≫ c =
    (Over.pullback X.hom).map (testProjection S (Over.mk p.s) ≫ f) ≫ a
  rw [Functor.map_comp, Category.assoc, hf]

/-- The chart identifications intertwine the two extensions. -/
private theorem commutes (f : S ⟶ A) (hf : (Over.pullback X.hom).map f ≫ a = c)
    {ha' : GeometricCentralizersAffine X J' a} {ha : GeometricCentralizersAffine X J a}
    {hc' : GeometricCentralizersAffine X J' c} {hc : GeometricCentralizersAffine X J c}
    {e' e} (he' : IsPicardChartEquiv X J' a c f ha' hc' e')
    (he : IsPicardChartEquiv X J a c f ha hc e) (p : Geometric S.left)
    (z : geometricPicardGroup X J' c hc' p) :
    e p (extension i hc' hc p z) = extension i ha' ha (p.map f.left) (e' p z) := by
  have hb : p.s ≫ S.hom = (p.s ≫ f.left) ≫ A.hom := by rw [Category.assoc, Over.w]
  apply eq_of_heq
  exact (he p _).symm.trans (onCurve_heq i hb (test_heq f hf p) (hc' p) (hc p)
    (ha' (p.map f.left)) (ha (p.map f.left)) z (e' p z) (he' p z))

end GeometricExtension

section Charts

open Langlands.AlgebraicGeometry.EtaleRelationQuotient renaming projection → latticeProjection

/-- A quotient comparison acts as prescribed for *any* identifications
respecting the labels, since the neutral labels exhaust each stalk. -/
private theorem quotient_values {Y : Scheme.{u}} {A B : Geometric Y → AddCommGrpCat.{u+1}}
    {N : Type u} [AddCommGroup N] {L' L : Y → AddSubgroup N}
    {R : ∀ U, Set (Values A U)} {S : ∀ U, Set (Values B U)}
    {q' : GeometricComponentMaps A N} {q : GeometricComponentMaps B N}
    {d' d} (hd' : Identifies R q' L' d') (hd : Identifies S q L d)
    (h : GeometricComponentHom A B) (surj : ∀ p, Function.Surjective (q' p))
    (hq : ∀ p m, h p (q' p m) = q p m) (l : sheaf L' ⟶ sheaf L)
    (hl : latticeProjection L' ≫ l = latticeProjection L)
    (V : Y.Etale) (s : (sheaf L').obj.obj (op V)) (p : Geometric Y)
    (t : (Scheme.pointSmallEtale p.s).fiber.obj V) :
    values d V (l.hom.app (op V) s) p t = h p (values d' V s p t) := by
  let Φ := Scheme.pointSmallEtale p.s
  obtain ⟨m, hm⟩ := surj p (values d' V s p t)
  have he : Φ.toPresheafFiber V t (sheaf L').obj s = germ (latticeProjection L') p.s V t m :=
    (d' p).injective (hm.symm.trans (hd'.1 p V t m).symm)
  have hg : Φ.sheafFiber.map l (germ (latticeProjection L') p.s V t m) =
      germ (latticeProjection L) p.s V t m := by
    rw [← hl]
    exact Φ.toPresheafFiber_naturality_apply l.hom V t
      ((latticeProjection L').hom.app (op V) ((toSheafify Y.smallEtaleTopology
        ((Functor.const Y.Etaleᵒᵖ).obj (AddCommGrpCat.of N))).app (op V) m))
  rw [← hm, hq]
  exact (congrArg (d p) ((Φ.toPresheafFiber_naturality_apply l.hom V t s).symm.trans
    ((congrArg (Φ.sheafFiber.map l) he).trans hg))).trans (hd.1 p V t m)

variable {B : Scheme.{u}} {X A S : Over B} {C : Over X.left}
  {J J' : CommGroupScheme C.left} [Smooth J.X.hom] [Smooth J'.X.hom] (i : J' ⟶ J)
  {a : Parameter X C A} {c : Parameter X C S}
  (F' : PicardComponentSheaf X J' a) (F : PicardComponentSheaf X J a)
  (f : S ⟶ A) [Etale f.left]
  {hc' : GeometricCentralizersAffine X J' c} {hc : GeometricCentralizersAffine X J c}
  {N : Type u} [AddCommGroup N] {L' L : S.left → AddSubgroup N}
  {q' : GeometricComponentMaps (geometricPicardGroup X J' c hc') N}
  {q : GeometricComponentMaps (geometricPicardGroup X J c hc) N}

/-- Transfer the pointed quotient morphism to the two restrictions.
Injectivity of `chartValues` gives its action at every lift on a composite test. -/
private theorem onChart (hf : (Over.pullback X.hom).map f ≫ a = c)
    (hr' : F'.RestrictsBy c f hc' q' L') (hr : F.RestrictsBy c f hc q L)
    (surj : ∀ p, Function.Surjective (q' p)) (hq : ∀ p m, extension i hc' hc p (q' p m) = q p m)
    (l : sheaf L' ⟶ sheaf L) (hl : Epi l ∧ latticeProjection L' ≫ l = latticeProjection L) :
    ∃ k : (restriction f.left _).obj F'.obj ⟶ (restriction f.left _).obj F.obj,
      (Epi k ∧ ∀ (V : S.left.Etale) (s : F'.obj.obj.obj (op ((siteMap f.left).obj V))) p t,
        values F.stalks _ (k.hom.app (op V) s) p t =
          extension i F'.affine F.affine p (values F'.stalks _ s p t)) ∧
      ∃ (j' : (restriction f.left _).obj F'.obj ≅ sheaf L')
        (j : (restriction f.left _).obj F.obj ≅ sheaf L),
        F'.IsChartIso c f hc' q' L' j' ∧ F.IsChartIso c f hc q L j ∧
          latticeProjection L' ≫ j'.inv ≫ k ≫ j.hom = latticeProjection L := by
  obtain ⟨e', d', he', hd', j', hj', _⟩ := hr'
  obtain ⟨e, d, he, hd, j, hj, _⟩ := hr
  let k := j'.hom ≫ l ≫ j.inv
  have epi : Epi k := (epi_comp_iff_of_epi j'.hom _).mpr
    ((epi_comp_iff_of_isIso l j.inv).mpr hl.1)
  have hk : k ≫ j.hom = j'.hom ≫ l := by simp [k]
  refine ⟨k, ⟨epi, ?_⟩,
    j', j, ⟨e', d', he', hd', hj'⟩, ⟨e, d, he, hd, hj⟩, ?_⟩
  · intro V s
    suffices values F.stalks ((siteMap f.left).obj V) (k.hom.app (op V) s) =
        fun p t => extension i F'.affine F.affine p (values F'.stalks _ s p t) from
      fun p t => congrFun (congrFun this p) t
    apply chart_injective f.left V
    refine (hj V (k.hom.app (op V) s)).symm.trans ?_
    have hks : j.hom.hom.app (op V) (k.hom.app (op V) s) =
        l.hom.app (op V) (j'.hom.hom.app (op V) s) :=
      congrArg (fun m => m.hom.app (op V) s) hk
    erw [hks]
    funext p t
    have heq := congrFun (congrFun (hj' V s) p) t
    exact (congrArg (e p) (quotient_values hd' hd (extension i hc' hc) surj hq l hl.2
      V (j'.hom.hom.app (op V) s) p t)).trans ((commutes i f hf he' he p _).trans
        (congrArg (extension i F'.affine F.affine (p.map f.left)) heq))
  · rw [hk, Iso.inv_hom_id_assoc, hl.2]

end Charts

/-- The composite through the regular locus is the pointed parameter. -/
private theorem pointed_eq {B : Scheme.{u}} {X A : Over B} {T C : Over X.left}
    [Smooth X.hom] (rs : C.left.Opens) (a : Parameter X C A) (π : T ⟶ C)
    (x : Over.mk (𝟙 B) ⟶ X) :
    (Over.pullback X.hom).map (pointedToRegular X rs a π x) ≫ regularParameter X rs a =
      pointedParameter X rs a π x := by
  rw [regularParameter, ← Category.assoc, ← Functor.map_comp, pointedParameter]
  congr 2
  apply Over.OverMorphism.ext
  change forgetToRegular X rs a π (fixedMark X x A) ≫ (genericallyRegular X rs a).ι = _
  rw [forgetToRegular, Category.assoc, Scheme.homOfLE_ι]
  rfl

end RegularExtension

open RegularExtension
open Langlands.AlgebraicGeometry.EtaleRelationQuotient renaming projection → latticeProjection

/-- Extension on every geometric curve gives the unique epimorphism of the regular
component sheaves with the pointed lattice comparisons. -/
theorem regularPicardExtension : RegularPicardExtensionStatement.{u,v,w,d,e} := by
  intro k _ _ X _ _ _ A _ T C π _ rs _ P _ a J J' _ _ _ _ i hi
    I M _ N _ _ _ R G _ _ ρ K _ _ _ W₀ D compat c F' F
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 X.hom
  let Mark := Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X
  let S := pointedSpace X rs a π
  let b := pointedParameter X rs a π
  let f := pointedToRegular X rs a π
  let p := fun x : Mark => (D x).label ∘ (D x).strata.label
  let L' := fun x => neutralRelations ρ ∘ p x
  let L := fun x => componentRelations ρ W₀ ∘ p x
  obtain ⟨het, cover, _⟩ := pointedAnisotropic.{u,d,u} k X A T C π rs a
  have et (x : Mark) : Etale (f x).left := het x
  have charts (x : Mark) :
      ∃ m : (restriction (f x).left _).obj F'.obj ⟶ (restriction (f x).left _).obj F.obj,
        (Epi m ∧ ∀ (V : (S x).left.Etale)
          (s : F'.obj.obj.obj (op ((siteMap (f x).left).obj V))) r t,
          values F.stalks _ (m.hom.app (op V) s) r t =
            extension i F'.affine F.affine r (values F'.stalks _ s r t)) ∧
        ∃ (j' : (restriction (f x).left _).obj F'.obj ≅ sheaf (L' x))
          (j : (restriction (f x).left _).obj F.obj ≅ sheaf (L x)),
          F'.IsChartIso (b x) (f x) (D x).neutral.affine (D x).neutral.q (L' x) j' ∧
          F.IsChartIso (b x) (f x) (D x).full.affine (D x).full.q (L x) j ∧
          latticeProjection (L' x) ≫ j'.inv ≫ m ≫ j.hom = latticeProjection (L x) := by
    obtain ⟨_, hr, hr'⟩ :=
      (regularPicardSheaves k X A T C π rs P a J J' i hi I M N R G ρ K W₀ D).2 F F' x
    obtain ⟨hq, ⟨l, hl, _⟩, hproj⟩ :=
      (pointedPicardExtension k X A T C π rs P a x (D x).r (D x).lift J J' i hi I M N R
        (D x).full (D x).neutral (compat x) (D x).strata G ρ K W₀ (D x).label (D x).mono
        (D x).neutralDual (D x).fullDual).2 _
          (isExtension i (D x).neutral.affine (D x).full.affine)
    exact onChart i F' F (f x) (pointed_eq rs a π x) hr' hr
      (fun r => ((D x).neutralDual r).1) hq l ((hproj l).mp hl)
  choose m hm using charts
  obtain ⟨⟨g, hg, unique⟩, H⟩ := descend (d := F'.stalks) (fun x => (S x).left)
    (fun x => (f x).left) et cover (extension i F'.affine F.affine) F.sections m
    (fun x => (hm x).1)
  refine ⟨⟨g, (extension_iff i F' F g).mpr hg,
    fun g' hg' => unique g' ((extension_iff i F' F g').mp hg')⟩, ?_⟩
  intro g' hg'
  obtain ⟨epi, eq⟩ := H g' ((extension_iff i F' F g').mp hg')
  refine ⟨epi, ?_⟩
  intro x px bx fx Lx' Lx
  refine ⟨et x, ?_⟩
  rw [eq x]
  exact (hm x).2

end Langlands.Ngo.Hitchin
