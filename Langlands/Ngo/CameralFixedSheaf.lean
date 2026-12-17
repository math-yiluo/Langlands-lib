import Langlands.Ngo.CameralFixedChart
import Langlands.Ngo.CameralTwistedFixed

/-! # The sheaf of equivariant cameral families -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme
open Langlands.GroupScheme.RelativeMultiplicativeType
open Langlands.Ngo.ToralTwist
open scoped CategoryTheory.MonObj
universe u v w z

namespace Langlands.Ngo.Cameral

variable {k : Type u} [Field k] {I : Type w} [Finite I] {X : Type u} {Y : Type z}
  [AddCommGroup X] [AddCommGroup Y] {P : RootDatum I X Y}
  {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of k)}
  {D E : Type v} [Group D] {ρ : EtaleRightTorsor S D} [Group E] {Q : EtaleRightTorsor S E}
  {a : D →* P.Aut} {θ : E →* D} {A : ToralTwist f ρ a}
  {δ : Q.ChangeOfGroup ρ θ} {T U V : Over S} {c : T ⟶ A.base.bundle}

namespace FixedSheaf

abbrev down (A : ToralTwist f ρ a) := Over.map A.base.bundle.hom

variable {L M N O : Over A.base.bundle.left}

def par (L : Over A.base.bundle.left) : (down A).obj L ⟶ A.base.bundle :=
  Over.homMk L.hom rfl

theorem par_w (g : M ⟶ L) : (down A).map g ≫ par L = par M :=
  Over.OverMorphism.ext (Over.w g)

abbrev Fr (A : ToralTwist f ρ a) (δ : Q.ChangeOfGroup ρ θ) (L : Over A.base.bundle.left) :=
  Frame A δ (par L)

def res (g : M ⟶ L) (p : Fr A δ L) : Fr A δ M := p.restrict ((down A).map g) (par_w g)

theorem res_comp (g : M ⟶ L) (h : N ⟶ M) (p : Fr A δ L) :
    res (h ≫ g) p = res h (res g p) := by
  apply Frame.ext
  · change Q.F.map ((down A).map (h ≫ g)).op p.s = _
    rw [Functor.map_comp, frame_map]; rfl
  · change (down A).map (h ≫ g) ≫ p.x = _
    rw [Functor.map_comp, Category.assoc]; rfl

theorem res_id (p : Fr A δ L) : res (𝟙 L) p = p := by
  apply Frame.ext <;> simp [res, Frame.restrict]

abbrev Value (X : Type u) [AddCommGroup X] {B : Scheme.{u}} (L : Over B) := TorusValue X L

@[ext] structure Point (A : ToralTwist f ρ a) (δ : Q.ChangeOfGroup ρ θ)
    (L : Over A.base.bundle.left) where
  coord {M : Over A.base.bundle.left} (g : M ⟶ L) (p : Fr A δ M) : Value X M
  nat {M N : Over A.base.bundle.left} (g : M ⟶ L) (p : Fr A δ M) (h : N ⟶ M) :
    coord (h ≫ g) (res h p) = torusRes h (coord g p)
  move {M : Over A.base.bundle.left} (g : M ⟶ L) (p : Fr A δ M)
    (q : P.weylGroup ⋊[weylAction (a.comp θ)] E) (χ : X) :
    coord g (p.move q) (.ofAdd χ) = coord g p (.ofAdd ((weylLift (a.comp θ) q).weightEquiv χ))

def Point.restrict (z : Point A δ L) (f : M ⟶ L) : Point A δ M where
  coord g p := z.coord (g ≫ f) p
  nat g p h := by rw [Category.assoc]; exact z.nat _ p h
  move g p := z.move _ p

def points (A : ToralTwist f ρ a) (δ : Q.ChangeOfGroup ρ θ) :
    (Over A.base.bundle.left)ᵒᵖ ⥤ Type (max (u+1) v) where
  obj L := Point A δ L.unop
  map g := ↾fun z => z.restrict g.unop
  map_id L := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Point.ext
    funext M g p
    exact congrArg (fun l => z.coord l p) (Category.comp_id g)
  map_comp g h := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Point.ext
    funext M l p
    exact congrArg (fun k => z.coord k p) (Category.assoc l h.unop g.unop).symm

section Comparison

variable {b : U ⟶ A.base.bundle}

def forgetPar (c : T ⟶ A.base.bundle) : (down A).obj (Over.mk c.left) ⟶ T :=
  Over.homMk (𝟙 T.left) (by simp)

def toPar (c : T ⟶ A.base.bundle) (g : M ⟶ Over.mk c.left) : (down A).obj M ⟶ T :=
  (down A).map g ≫ forgetPar c

theorem toPar_w (c : T ⟶ A.base.bundle) (g : M ⟶ Over.mk c.left) :
    toPar c g ≫ c = par M := by
  apply Over.OverMorphism.ext
  change (g.left ≫ 𝟙 _) ≫ c.left = M.hom
  rw [Category.comp_id]; exact Over.w g

theorem toPar_comp (c : T ⟶ A.base.bundle) (g : M ⟶ Over.mk c.left) (h : N ⟶ M) :
    toPar c (h ≫ g) = (down A).map h ≫ toPar c g := by
  rw [toPar, Functor.map_comp, Category.assoc]; rfl

def read (c : T ⟶ A.base.bundle) (y : families A δ c) : Point A δ (Over.mk c.left) where
  coord g p := y.val _ (toPar c g) (p.relabel (toPar_w c g).symm)
  nat g p h := by
    apply MonoidHom.ext
    intro χ
    refine Eq.trans ?_ (y.property.1 (toPar c g) (p.relabel (toPar_w c g).symm)
      ((down A).map h) χ.toAdd)
    exact DFunLike.congr_fun (value_congr y (toPar_comp c g h) rfl rfl) χ
  move g p q χ := y.property.2 _ (p.relabel (toPar_w c g).symm) q χ

def liftFr (p : Frame A δ c) : Fr A δ (Over.mk c.left) :=
  p.restrict (forgetPar c) (Over.OverMorphism.ext (Category.id_comp _))

theorem liftFr_res (p : Frame A δ c) (g : U ⟶ T) (h : g ≫ c = b) :
    liftFr (p.restrict g h) = res (overParameter g h) (liftFr p) := by
  have e : forgetPar b ≫ g = (down A).map (overParameter g h) ≫ forgetPar c :=
    Over.OverMorphism.ext ((Category.id_comp _).trans (Category.comp_id _).symm)
  apply Frame.ext
  · change Q.F.map (forgetPar b).op (Q.F.map g.op p.s) = _
    rw [← frame_map, e, frame_map]; rfl
  · change forgetPar b ≫ g ≫ p.x = _
    rw [← Category.assoc, e, Category.assoc]; rfl

def build (c : T ⟶ A.base.bundle) (z : Point A δ (Over.mk c.left)) : families A δ c :=
  ⟨fun _ g p => z.coord (overParameter g rfl) (liftFr p), by
    constructor
    · intro U V g p h χ
      let l := overParameter h (Category.assoc h g c).symm
      have e : overParameter (c := c) (h ≫ g) rfl = l ≫ overParameter g rfl :=
        Over.OverMorphism.ext rfl
      dsimp only
      rw [e, liftFr_res, z.nat]
      rfl
    · intro U g p q χ
      dsimp only [liftFr]
      rw [Frame.restrict_move]
      exact z.move _ _ q χ⟩

theorem build_read (y : families A δ c) : build c (read c y) = y := by
  apply Subtype.ext
  funext U g p
  let l := overParameter (c := c) g rfl
  let h := forgetPar (g ≫ c)
  have e : toPar c l = h ≫ g := Over.OverMorphism.ext
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  apply MonoidHom.ext
  intro χ
  refine (DFunLike.congr_fun (value_congr y (p := (liftFr p).relabel (toPar_w c l).symm)
    (p' := subFrame g p h) e rfl rfl) χ).trans ?_
  rw [show y.val _ (h ≫ g) (subFrame g p h) χ = _ from y.property.1 g p h χ.toAdd]
  simp [h, forgetPar]

theorem read_build (z : Point A δ (Over.mk c.left)) : read c (build c z) = z := by
  apply Point.ext
  funext M g p
  let l := toPar c g
  let h : Over.mk (l ≫ c).left ⟶ M := Over.homMk (𝟙 _) (by
    rw [Category.id_comp]; exact (congrArg Over.Hom.left (toPar_w c g)).symm)
  have e : overParameter (c := c) l rfl = h ≫ g := Over.OverMorphism.ext
    ((Category.comp_id _).trans (Category.id_comp _).symm)
  have eh : liftFr (p.relabel (toPar_w c g).symm) = res h p := by
    have eh' : forgetPar (l ≫ c) = (down A).map h := Over.OverMorphism.ext rfl
    apply Frame.ext
    · change Q.F.map (forgetPar (l ≫ c)).op p.s = _
      rw [eh']; rfl
    · change forgetPar (l ≫ c) ≫ p.x = _
      rw [eh']; rfl
  change z.coord (overParameter l rfl) (liftFr (p.relabel (toPar_w c g).symm)) = _
  rw [e, eh, z.nat]
  ext χ
  simp [torusRes, h]

end Comparison

section Gluing

private def torus (B : Scheme.{u}) (X : Type u) [AddCommGroup X] :
    (Over B)ᵒᵖ ⥤ Type u where
  obj L := Value X L.unop
  map g := ↾fun y => torusRes g.unop y
  map_id L := by
    apply ConcreteCategory.hom_ext
    intro y
    apply MonoidHom.ext
    intro χ
    simp [torusRes]
  map_comp g h := by
    apply ConcreteCategory.hom_ext
    intro y
    apply MonoidHom.ext
    intro χ
    apply Units.ext
    simp [torusRes]

private def torusRep (B : Scheme.{u}) (X : Type u) [AddCommGroup X] :
    (torus B X).RepresentableBy (diagonalizable B X).X where
  homEquiv {M} := (pointsEquiv B X M).toEquiv
  homEquiv_comp g y := MonoidHom.ext fun χ => pointsEquiv_naturality g y χ.toAdd

variable {J : GrothendieckTopology (Over A.base.bundle.left)} [J.Subcanonical] {R : Sieve L}
  (s : Presieve.FamilyOfElements (points A δ) R.arrows)
  (hs : s.Compatible) (hR : R ∈ J L)

private def matching (g : M ⟶ L) (p : Fr A δ M) :
    Presieve.FamilyOfElements (torus A.base.bundle.left X) (R.pullback g).arrows :=
  fun _ h hh => (s (h ≫ g) hh).coord (𝟙 _) (res h p)

private theorem family_congr {g g' : M ⟶ L} {hg : R g} {hg' : R g'} (e : g = g') :
    s g hg = s g' hg' := by subst g'; rfl

include hs in
private theorem compatible (g : M ⟶ L) (p : Fr A δ M) : (matching s g p).Compatible := by
  apply (Presieve.compatible_iff_sieveCompatible _).mpr
  intro N O h k hh
  let z := s (h ≫ g) hh
  change (s ((k ≫ h) ≫ g) _).coord _ _ = torusRes k (z.coord (𝟙 _) (res h p))
  rw [← z.nat, Category.comp_id, res_comp]
  have hh' : R ((k ≫ h) ≫ g) := (R.pullback g).downward_closed hh k
  have he : s ((k ≫ h) ≫ g) hh' = z.restrict k :=
    (family_congr s (Category.assoc k h g)).trans (hs.to_sieveCompatible (h ≫ g) k hh)
  rw [he]
  change z.coord (𝟙 _ ≫ k) _ = _
  rw [Category.id_comp]

include hR in
private theorem sheafFor (g : M ⟶ L) :
    Presieve.IsSheafFor (torus A.base.bundle.left X) (R.pullback g).arrows := by
  let := (torusRep A.base.bundle.left X).isRepresentable
  exact GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _ _
    (J.pullback_stable g hR)

private def glueCoord (g : M ⟶ L) (p : Fr A δ M) : Value X M :=
  (sheafFor hR g).amalgamate (matching s g p) (compatible s hs g p)

private theorem glueCoord_spec (g : M ⟶ L) (p : Fr A δ M) (h : N ⟶ M)
    (hh : R (h ≫ g)) : torusRes h (glueCoord s hs hR g p) =
      (s (h ≫ g) hh).coord (𝟙 _) (res h p) :=
  (sheafFor hR g).valid_glue (compatible s hs g p) h hh

private def glue : Point A δ L where
  coord g p := glueCoord s hs hR g p
  nat g p h := by
    apply (sheafFor hR (h ≫ g)).isSeparatedFor.ext
    intro O k hk
    change torusRes k (glueCoord s hs hR (h ≫ g) (res h p)) = _
    rw [glueCoord_spec s hs hR _ _ _ hk]
    have e : torusRes k (torusRes h (glueCoord s hs hR g p)) =
        torusRes (k ≫ h) (glueCoord s hs hR g p) :=
      ((torus _ X).map_comp_apply h.op k.op _).symm
    refine Eq.trans ?_ e.symm
    rw [glueCoord_spec s hs hR _ _ _ (show R ((k ≫ h) ≫ g) by rw [Category.assoc]; exact hk),
      res_comp, family_congr s (hg' := hk) (Category.assoc k h g)]
  move g p q χ := by
    let m := (weylLift (a.comp θ) q).weightEquiv.toAddEquiv.toAddMonoidHom.toMultiplicative
    suffices glueCoord s hs hR g (p.move q) = (glueCoord s hs hR g p).comp m from
      DFunLike.congr_fun this (.ofAdd χ)
    apply (sheafFor hR g).isSeparatedFor.ext
    intro N h hh
    change torusRes h (glueCoord s hs hR g (p.move q)) = (torusRes h (glueCoord s hs hR g p)).comp m
    rw [glueCoord_spec s hs hR _ _ _ hh, glueCoord_spec s hs hR _ _ _ hh]
    have he : res h (p.move q) = (res h p).move q := Frame.restrict_move _ _ _ _
    rw [he]
    exact MonoidHom.ext fun x => (s (h ≫ g) hh).move _ _ q x.toAdd

private theorem glueCoord_mem (g : M ⟶ L) (p : Fr A δ M) (hg : R g) :
    glueCoord s hs hR g p = (s g hg).coord (𝟙 _) p := by
  have he := glueCoord_spec s hs hR g p (𝟙 _) (by simpa using hg)
  rw [res_id, family_congr s (hg' := hg) (Category.id_comp g)] at he
  exact ((torus _ X).map_id_apply (op M) (glueCoord s hs hR g p)).symm.trans he

private theorem glue_spec : s.IsAmalgamation (glue s hs hR) := by
  intro M g hg
  apply Point.ext
  funext N h p
  change glueCoord s hs hR (h ≫ g) p = (s g hg).coord h p
  rw [glueCoord_mem s hs hR _ _ (R.downward_closed hg h), hs.to_sieveCompatible g h hg]
  change (s g hg).coord (𝟙 _ ≫ h) _ = _
  rw [Category.id_comp]

private theorem glue_unique (z : Point A δ L) (hz : s.IsAmalgamation z) : z = glue s hs hR := by
  apply Point.ext
  funext M g p
  apply (sheafFor hR g).isSeparatedFor.ext
  intro N h hh
  change torusRes h (z.coord g p) = torusRes h (glueCoord s hs hR g p)
  rw [← z.nat, glueCoord_spec s hs hR _ _ _ hh, ← hz (h ≫ g) hh]
  change _ = z.coord (𝟙 _ ≫ h ≫ g) _
  rw [Category.id_comp]

theorem points_isSheaf (A : ToralTwist f ρ a) (δ : Q.ChangeOfGroup ρ θ)
    (J : GrothendieckTopology (Over A.base.bundle.left)) [J.Subcanonical] :
    Presieve.IsSheaf J (points A δ) := by
  intro T R hR s hs
  exact ⟨glue s hs hR, glue_spec s hs hR, glue_unique s hs hR⟩

end Gluing

open Langlands.AlgebraicGeometry.AlgebraicSpace

section Size

private theorem small_families (δ : Q.ChangeOfGroup ρ θ) (c : T ⟶ A.base.bundle) :
    Small.{u+1} (families A δ c) := by
  let record (y : families A δ c) (U : Over S) (g : U ⟶ T)
      (e : Nonempty (Q.F.obj (op U))) (V : Over S) (l : V ⟶ U)
      (x : V ⟶ (Over.pullback f).obj (toralSpace k X))
      (hx : A.base.chart (δ.map.app _ (Q.F.map l.op (Classical.choice e)))
        (x ≫ (Over.pullback f).map (toralCover k P)) = l ≫ g ≫ c) :=
    (familyRes g (c := c) rfl y).val V l ⟨_, x, hx⟩
  apply small_of_injective.{u+1} (f := record)
  intro y z hy
  apply Subtype.ext
  funext U g p
  let e : Nonempty (Q.F.obj (op U)) := ⟨p.s⟩
  let d := FamilyChart.read (s := Classical.choice e) (familyRes g (c := c) rfl y)
  have h : familyRes g (c := c) rfl y = familyRes g (c := c) rfl z := by
    refine (FamilyChart.existsUnique d).unique (fun _ _ _ => rfl) ?_
    intro V l q hq
    have hx : A.base.chart (δ.map.app _ (Q.F.map l.op (Classical.choice e)))
        (q.x ≫ (Over.pullback f).map (toralCover k P)) = l ≫ g ≫ c := by
      rw [← hq]; exact q.covers
    have eq : q = ⟨_, q.x, hx⟩ := Frame.ext hq rfl
    change (familyRes g (c := c) rfl z).val V l q = (familyRes g (c := c) rfl y).val V l q
    rw [eq]
    exact (congrArg (fun a => a U g e V l q.x hx) hy).symm
  let q := p.relabel (Category.id_comp _).symm
  exact (value_congr y (p := p) (p' := q.relabel (by rw [Category.id_comp, Category.id_comp]))
    (Category.id_comp g).symm rfl rfl).trans
    ((congrArg (fun a => a.val U (𝟙 U) q) h).trans (value_congr z (Category.id_comp g) rfl rfl))

variable (A δ)

private theorem points_small : FunctorToTypes.Small.{u+1} (points A δ) := by
  intro L
  let := small_families δ (par L.unop)
  exact small_of_injective (Function.LeftInverse.injective
    (f := build (δ := δ) (par L.unop)) (g := read _) (fun z => read_build z))

attribute [local instance] points_small

abbrev functor : Langlands.AlgebraicGeometry.AlgebraicSpace.Presheaf A.base.bundle.left :=
  FunctorToTypes.shrink.{u+1} (points A δ)

def decode (L : Over A.base.bundle.left) : (functor A δ).obj (op L) ≃ Point A δ L :=
  (equivShrink.{u+1} ((points A δ).obj (op L))).symm

theorem decode_map (g : M ⟶ L) (z : (functor A δ).obj (op L)) :
    decode A δ M ((functor A δ).map g.op z) = (decode A δ L z).restrict g :=
  (equivShrink.{u+1} ((points A δ).obj (op M))).symm_apply_apply _

theorem isSheaf : CategoryTheory.Presheaf.IsSheaf (fppfTopology A.base.bundle.left) (functor A δ) := by
  let d : (functor A δ) ⋙ uliftFunctor.{v} ≅ points A δ :=
    NatIso.ofComponents (fun L => (Equiv.ulift.trans (decode A δ L.unop)).toIso) (by
      intro L M g
      apply ConcreteCategory.hom_ext
      intro z
      exact decode_map A δ g.unop z.down)
  apply (isSheaf_iff_isSheaf_of_type _ _).mpr
  apply (Presieve.isSheaf_comp_uliftFunctor_iff.{u + 1,v} _).mp
  exact Presieve.isSheaf_iso _ d.symm (points_isSheaf A δ _)

end Size

def equiv (δ : Q.ChangeOfGroup ρ θ) (c : T ⟶ A.base.bundle) :
    (functor A δ).obj (op (Over.mk c.left)) ≃ families A δ c :=
  (decode A δ _).trans ⟨build c, read c, read_build, build_read⟩

theorem equiv_map {b : U ⟶ A.base.bundle} (g : U ⟶ T) (h : g ≫ c = b)
    (z : (functor A δ).obj (op (Over.mk c.left))) :
    equiv δ b ((functor A δ).map (overParameter g h).op z) = familyRes g h (equiv δ c z) := by
  change build b (decode A δ _ _) = familyRes g h (build c (decode A δ _ z))
  rw [decode_map]
  let y := build c (decode A δ _ z)
  have he : (read c y).restrict (overParameter g h) = read b (familyRes g h y) := by
    apply Point.ext
    funext L l p
    refine value_congr y (Over.OverMorphism.ext ?_) rfl rfl
    change (l.left ≫ g.left) ≫ 𝟙 _ = (l.left ≫ 𝟙 _) ≫ g.left
    simp
  rw [show read c y = _ from read_build (decode A δ _ z)] at he
  rw [he, build_read]

def change (A : ToralTwist f ρ a) (δ : Q.ChangeOfGroup ρ θ) :
    functor A (.id ρ) ⟶ functor A δ where
  app L := ↾fun z => (equiv δ (par L.unop)).symm (reframe δ _ (equiv (.id ρ) (par L.unop) z))
  naturality L M g := by
    apply ConcreteCategory.hom_ext
    intro z
    let h := (down A).map g.unop
    have eh := par_w g.unop
    apply (equiv δ (par M.unop)).injective
    change equiv δ _ ((equiv δ _).symm (reframe δ _ (equiv (.id ρ) (par M.unop)
      ((functor A (.id ρ)).map (overParameter h eh).op z)))) =
      equiv δ (par M.unop) ((functor A δ).map (overParameter h eh).op
        ((equiv δ (par L.unop)).symm (reframe δ _ (equiv (.id ρ) (par L.unop) z))))
    rw [Equiv.apply_symm_apply, equiv_map h eh, equiv_map h eh, Equiv.apply_symm_apply]
    rfl

end FixedSheaf
end Langlands.Ngo.Cameral
