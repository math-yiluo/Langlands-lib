import Langlands.Ngo.Hitchin.TorusEvaluation
import Langlands.Ngo.Hitchin.CameralLineChart
import Langlands.Ngo.Hitchin.LineTwistOpen
import Langlands.Ngo.Hitchin.TwistedStabilizer
import Langlands.GroupScheme.Torus.RelativeDiagonalizableHomLocality

/-! # Evaluation of the line twisted group in all frames -/

noncomputable section
universe u v w z
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open Langlands.GroupScheme.RelativeMultiplicativeType
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

attribute [local instance] finite_weylGroup

variable {B : Scheme.{u}} {X : Over B} {k : Type u} [Field k]
  {M : Type u} [AddCommGroup M] {I : Type w} [Finite I] {N : Type z} [AddCommGroup N]
  {R : RootDatum I M N} {Θ : Type v} [Group Θ] {ρ : EtaleRightTorsor X.left Θ}
  {act : Θ →* R.Aut} {f : X.left ⟶ Spec (.of k)} {Tw : ToralTwist f ρ act}
  {P : Over X.left} (s : ρ.F.obj (op P))
  {d : ToralDilation k R} (E : Tw.Dilation d) (D : LineBundle X.left)

namespace RegularTorusFrame

/-- Read a frame of the twisted cover in a line frame. No regularity is
imposed on the frame. -/
def untwistTop {V : Over (E.twistedBase D).left}
    (F : RegularTorusFrame ⊤ (E.twistedCover D) P V)
    (e : LineFrame D ((Over.map (E.twistedBase D).hom).obj V)) :
    RegularTorusFrame ⊤ Tw.cover P
      (Over.mk ((scalarTwist (.ofGm E.baseAction) D).chart e (𝟙 _ ≫ basePoint V)).left) where
  b := ((scalarTwist (.ofGm E.spaceAction) D).chart e F.toralPoint).left
  w := F.w
  toral := by
    have h := Dilation.Equivariant.map_chart E.cover_equivariant
      (scalarTwist _ D) (scalarTwist _ D) e F.toralPoint
    change (scalarTwist (.ofGm E.baseAction) D).chart e (F.toralPoint ≫ E.twistedCover D) = _ at h
    rw [F.toralPoint_base] at h
    rw [Category.id_comp]
    exact congrArg Over.Hom.left h.symm
  regular := fun _ _ => trivial
  outer := F.outer.trans (Over.w ((scalarTwist (.ofGm E.baseAction) D).chart e
    (𝟙 _ ≫ basePoint V))).symm

/-- Express the toral lift in the outer frame determined by the map to `P`.
No regularity is imposed on the frame. -/
def cameralTop {V : Over Tw.base.bundle.left} (F : RegularTorusFrame ⊤ Tw.cover P V) :
    Cameral.Frame Tw (.id ρ) (basePoint V) :=
  Cameral.Frame.ofLift (ρ.F.map F.outerPoint.op s) ⟨F.toralPoint, F.toralPoint_base⟩

/-- On regular frames, reading in a line frame is the regular untwisting. -/
theorem widen_untwistTop_cameralTop {V : Over (E.twistedBase D).left}
    (F : RegularTorusFrame (E.twistedRegular D) (E.twistedCover D) P V)
    (e : LineFrame D ((Over.map (E.twistedBase D).hom).obj V)) :
    (F.widen.untwistTop E D e).cameralTop s = (F.untwist E D e).cameral s := rfl

end RegularTorusFrame

variable {J : CommGroupScheme Tw.base.bundle.left} (u : Cameral.Evaluation Tw J.toGrp)
  {σ : Dilation ((Over.map Tw.base.bundle.hom).obj J.X)}
  (h : GroupDilation J.toGrp (.ofGm E.baseAction) σ)

local notation "Qd" => scalarTwist (Dilation.ofGm E.baseAction) D
local notation "Sd" => scalarTwist (Dilation.ofGm E.spaceAction) D
local notation "Ld" => scalarTwist σ D

/-- Evaluate a point of the line twisted group in a frame of the twisted
cover: read the frame and the point in the same line frame and evaluate on
the cameral cover. -/
def framedTop {V : Over (E.twistedBase D).left}
    (F : RegularTorusFrame ⊤ (E.twistedCover D) P V)
    (e : LineFrame D ((Over.map (E.twistedBase D).hom).obj V)) :
    (V ⟶ (h.commGroup Ld Qd).X) →* (Multiplicative M →* Γ(V.left, ⊤)ˣ) :=
  (u.eval ((F.untwistTop E D e).cameralTop s)).comp (h.coord Ld Qd V (𝟙 _) e)

/-- On regular frames the evaluation in a line frame is the line twisted
regular chart. -/
theorem framedTop_widen (he : u.Regular) (hd : CameralDilationStatement.{u,v,w,z})
    (ht : TwistedTorusChartStatement.{u,v,w,z})
    (hs : ∀ Z : Over X.left, Function.Bijective fun t : Z ⟶ P => ρ.F.map t.op s)
    (W : Tw.Weyl) {V : Over (E.twistedBase D).left}
    (F : RegularTorusFrame (E.twistedRegular D) (E.twistedCover D) P V)
    (e : LineFrame D ((Over.map (E.twistedBase D).hom).obj V)) (g : V ⟶ (h.commGroup Ld Qd).X) :
    framedTop s E D u h F.widen e g = (cameralLineChart s u he E h hd ht hs W D).ev F g := by
  rw [(cameralLineChart_spec s u he E h hd ht hs W D).1 F e g]
  rfl

namespace RegularTorusFrame

omit [Finite I] in
theorem ext_fields {C T Z : Over X.left} {rs : C.left.Opens} {π : T ⟶ C} {V : Over C.left}
    {F G : RegularTorusFrame rs π Z V} (hb : F.b = G.b) (hw : F.w = G.w) : F = G := by
  cases F
  cases G
  congr

theorem cameralTop_lift {V : Over Tw.base.bundle.left} (F : RegularTorusFrame ⊤ Tw.cover P V) :
    (F.cameralTop s).lift = F.toralPoint := Cameral.Frame.ofLift_lift _ _

theorem cameralTop_restrict {V V' : Over Tw.base.bundle.left}
    (F : RegularTorusFrame ⊤ Tw.cover P V) (i : V' ⟶ V) :
    (F.restrict i).cameralTop s =
      (F.cameralTop s).restrict ((Over.map Tw.base.bundle.hom).map i) (map_basePoint i) := by
  apply Cameral.Frame.ext_lift
  · change ρ.F.map (((Over.map Tw.base.bundle.hom).map i) ≫ F.outerPoint).op s = _
    rw [op_comp, ρ.F.map_comp]
    rfl
  · rw [cameralTop_lift, Cameral.Frame.restrict_lift, cameralTop_lift]
    rfl

/-- The base chart of a line frame is natural under restriction. -/
theorem chart_basePoint_restrict {V V' : Over (E.twistedBase D).left} (p : V' ⟶ V)
    (e : LineFrame D ((Over.map (E.twistedBase D).hom).obj V)) :
    p.left ≫ ((Qd).chart e (𝟙 _ ≫ basePoint V)).left =
      ((Qd).chart (e.restrict ((Over.map (E.twistedBase D).hom).map p))
        (𝟙 _ ≫ basePoint V')).left := by
  have hc := (Qd).chart_natural e ((Over.map (E.twistedBase D).hom).map p) (𝟙 _ ≫ basePoint V)
  rw [Category.id_comp, map_basePoint] at hc
  rw [Category.id_comp, Category.id_comp]
  exact congrArg Over.Hom.left hc

/-- The restriction map between the untwisted tests. -/
def untwistHom {V V' : Over (E.twistedBase D).left} (p : V' ⟶ V)
    (e : LineFrame D ((Over.map (E.twistedBase D).hom).obj V)) :
    Over.mk ((Qd).chart (e.restrict ((Over.map (E.twistedBase D).hom).map p))
        (𝟙 _ ≫ basePoint V')).left ⟶ Over.mk ((Qd).chart e (𝟙 _ ≫ basePoint V)).left :=
  Over.homMk p.left (chart_basePoint_restrict E D p e)

theorem untwistTop_restrict {V V' : Over (E.twistedBase D).left}
    (F : RegularTorusFrame ⊤ (E.twistedCover D) P V) (p : V' ⟶ V)
    (e : LineFrame D ((Over.map (E.twistedBase D).hom).obj V)) :
    (F.restrict p).untwistTop E D (e.restrict ((Over.map (E.twistedBase D).hom).map p)) =
      (F.untwistTop E D e).restrict (untwistHom E D p e) := by
  let i := (Over.map (E.twistedBase D).hom).map p
  have ht : (F.restrict p).toralPoint = i ≫ F.toralPoint := Over.OverMorphism.ext rfl
  apply ext_fields
  · change ((Sd).chart (e.restrict i) (F.restrict p).toralPoint).left =
      (i ≫ (Sd).chart e F.toralPoint).left
    rw [ht, (Sd).chart_natural]
  · rfl

end RegularTorusFrame

/-- The coordinate of a point of the line twisted group is natural under
restriction of the test. -/
theorem coord_restrict {V V' : Over (E.twistedBase D).left} (p : V' ⟶ V)
    (e : LineFrame D ((Over.map (E.twistedBase D).hom).obj V)) (g : V ⟶ (h.commGroup Ld Qd).X) :
    h.coord Ld Qd V' (𝟙 _) (e.restrict ((Over.map (E.twistedBase D).hom).map p)) (p ≫ g) =
      Cameral.overParameter ((Over.map Tw.base.bundle.hom).map (RegularTorusFrame.untwistHom E D p e))
        (map_basePoint _) ≫ h.coord Ld Qd V (𝟙 _) e g := by
  let i := (Over.map (E.twistedBase D).hom).map p
  apply Over.OverMorphism.ext
  have hg : h.total Ld Qd V' (p ≫ g) = i ≫ h.total Ld Qd V g := Over.OverMorphism.ext rfl
  change ((Ld).chart (e.restrict i) (𝟙 _ ≫ h.total Ld Qd V' (p ≫ g))).left =
    p.left ≫ ((Ld).chart e (𝟙 _ ≫ h.total Ld Qd V g)).left
  rw [Category.id_comp (h.total Ld Qd V' (p ≫ g)), Category.id_comp (h.total Ld Qd V g), hg,
    ← (Ld).chart_natural]
  rfl

theorem framedTop_restrict_apply {V V' : Over (E.twistedBase D).left}
    (F : RegularTorusFrame ⊤ (E.twistedCover D) P V) (p : V' ⟶ V)
    (e : LineFrame D ((Over.map (E.twistedBase D).hom).obj V)) (g : V ⟶ (h.commGroup Ld Qd).X)
    (χ : M) :
    u.eval (((F.restrict p).untwistTop E D
        (e.restrict ((Over.map (E.twistedBase D).hom).map p))).cameralTop s)
      (h.coord Ld Qd V' (𝟙 _) (e.restrict ((Over.map (E.twistedBase D).hom).map p)) (p ≫ g))
      (Multiplicative.ofAdd χ) =
    Units.map p.left.appTop.hom.toMonoidHom
      (u.eval ((F.untwistTop E D e).cameralTop s) (h.coord Ld Qd V (𝟙 _) e g)
        (Multiplicative.ofAdd χ)) := by
  let q := RegularTorusFrame.untwistHom E D p e
  have hA : ((F.restrict p).untwistTop E D
      (e.restrict ((Over.map (E.twistedBase D).hom).map p))).cameralTop s =
      ((F.untwistTop E D e).cameralTop s).restrict ((Over.map Tw.base.bundle.hom).map q)
        (map_basePoint q) :=
    (congrArg (RegularTorusFrame.cameralTop s) (RegularTorusFrame.untwistTop_restrict E D F p e)).trans
      (RegularTorusFrame.cameralTop_restrict s _ q)
  refine (congrArg (fun A => u.eval A _ (Multiplicative.ofAdd χ)) hA).trans
    ((congrArg (fun y => u.eval (((F.untwistTop E D e).cameralTop s).restrict
      ((Over.map Tw.base.bundle.hom).map q) (map_basePoint q)) y (Multiplicative.ofAdd χ))
      (coord_restrict E D h p e g)).trans ?_)
  exact u.naturality _ _ _ _ χ

/-- Evaluation in a line frame is natural under restriction of the test. -/
theorem framedTop_restrict {V V' : Over (E.twistedBase D).left}
    (F : RegularTorusFrame ⊤ (E.twistedCover D) P V) (p : V' ⟶ V)
    (e : LineFrame D ((Over.map (E.twistedBase D).hom).obj V)) (g : V ⟶ (h.commGroup Ld Qd).X) :
    framedTop s E D u h (F.restrict p) (e.restrict ((Over.map (E.twistedBase D).hom).map p))
        (p ≫ g) =
      (Units.map p.left.appTop.hom.toMonoidHom).comp (framedTop s E D u h F e g) :=
  MonoidHom.ext fun χ => framedTop_restrict_apply s E D u h F p e g (Multiplicative.toAdd χ)

namespace RegularTorusFrame

theorem cameralTop_move
    (hs : ∀ Z : Over X.left, Function.Bijective fun t : Z ⟶ P => ρ.F.map t.op s)
    (W : Tw.Weyl) {V : Over Tw.base.bundle.left} (F : RegularTorusFrame ⊤ Tw.cover P V)
    (q : R.weylGroup ⋊[weylAction act] Θ) :
    (F.move (W.deckSections s hs) W.action (fun _ => W.act_cover) q).cameralTop s =
      (F.cameralTop s).move q := by
  apply Cameral.Frame.ext_lift
  · change ρ.F.map (F.outerPoint ≫ ((W.deckSections s hs).deck q.right⁻¹).asIso.hom).op s = _
    rw [op_comp, ρ.F.map_comp, types_comp_apply, W.deckSections_frame, inv_inv, ρ.restrict_act]
    rfl
  · rw [cameralTop_lift, Cameral.Frame.move_lift _ W, cameralTop_lift]
    change W.action.act (F.outerPoint ≫ (W.deckSections s hs).coord q.left⁻¹) F.toralPoint = _
    rw [W.deckSections_coord, W.naturality, ConstantFinite.comp_point]
    rfl

theorem untwistTop_move (W : Tw.Weyl) (Z : DeckSections P W.group (weylAction act))
    {V : Over (E.twistedBase D).left} (F : RegularTorusFrame ⊤ (E.twistedCover D) P V)
    (e : LineFrame D ((Over.map (E.twistedBase D).hom).obj V))
    (q : R.weylGroup ⋊[weylAction act] Θ) :
    (F.move Z (W.twistedAction E D) (W.twistedAction_invariant E D) q).untwistTop E D e =
      (F.untwistTop E D e).move Z W.action (fun _ => W.act_cover) q := by
  let c := (Qd).chart e (𝟙 _ ≫ basePoint V)
  let i : (Over.map Tw.base.bundle.hom).obj (Over.mk c.left) ⟶
      (Over.map (E.twistedBase D).hom).obj V :=
    Over.homMk (𝟙 V.left) ((Category.id_comp _).trans c.w.symm)
  have ho : (F.untwistTop E D e).outerPoint = i ≫ F.outerPoint :=
    Over.OverMorphism.ext (Category.id_comp F.w).symm
  have ht : (F.untwistTop E D e).toralPoint = i ≫ (Sd).chart e F.toralPoint :=
    Over.OverMorphism.ext (Category.id_comp _).symm
  apply ext_fields
  · let w := F.outerPoint ≫ Z.coord q.left⁻¹
    have hx : (Sd).chart e ((W.twistedAction E D).act w F.toralPoint) =
        W.action.act w ((Sd).chart e F.toralPoint) := W.twistedAction_chart E D e w F.toralPoint
    change ((Sd).chart e ((W.twistedAction E D).act w F.toralPoint)).left =
      (W.action.act ((F.untwistTop E D e).outerPoint ≫ Z.coord q.left⁻¹)
        (F.untwistTop E D e).toralPoint).left
    rw [hx, ho, ht, Category.assoc, ← SchemeAction.naturality]
    exact (Category.id_comp _).symm
  · rfl

end RegularTorusFrame

/-- Evaluation in a line frame follows the Weyl and outer translation of the
frame. -/
theorem framedTop_move
    (hs : ∀ Z : Over X.left, Function.Bijective fun t : Z ⟶ P => ρ.F.map t.op s)
    (W : Tw.Weyl) {V : Over (E.twistedBase D).left}
    (F : RegularTorusFrame ⊤ (E.twistedCover D) P V)
    (e : LineFrame D ((Over.map (E.twistedBase D).hom).obj V))
    (q : R.weylGroup ⋊[weylAction act] Θ) (g : V ⟶ (h.commGroup Ld Qd).X) (χ : M) :
    framedTop s E D u h (F.move (W.deckSections s hs) (W.twistedAction E D)
        (W.twistedAction_invariant E D) q) e g (Multiplicative.ofAdd χ) =
      framedTop s E D u h F e g (Multiplicative.ofAdd ((weylLift act q).weightEquiv χ)) := by
  have hA : ((F.move (W.deckSections s hs) (W.twistedAction E D)
      (W.twistedAction_invariant E D) q).untwistTop E D e).cameralTop s =
      ((F.untwistTop E D e).cameralTop s).move q :=
    (congrArg (RegularTorusFrame.cameralTop s)
      (RegularTorusFrame.untwistTop_move E D W _ F e q)).trans
      (RegularTorusFrame.cameralTop_move s hs W _ q)
  have h1 := congrArg (fun A : Cameral.Frame Tw (.id ρ)
      (basePoint (Over.mk ((Qd).chart e (𝟙 _ ≫ basePoint V)).left)) =>
    u.eval A (h.coord Ld Qd V (𝟙 _) e g) (Multiplicative.ofAdd χ)) hA
  exact h1.trans (u.move ((F.untwistTop E D e).cameralTop s) q (h.coord Ld Qd V (𝟙 _) e g) χ)

section OpenDescent

variable {Y : Scheme.{u}} {Wt : Over Y}

/-- A sieve containing open immersions whose images cover the test satisfies
the sheaf condition for every representable presheaf. -/
theorem openSieve_isSheafFor (C : Over Y) (S : Sieve Wt)
    (hS : ∀ z : Wt.left, ∃ (U : Over Y) (q : U ⟶ Wt), IsOpenImmersion q.left ∧ S q ∧
      z ∈ Set.range q.left) :
    Presieve.IsSheafFor (yoneda.obj C) S.arrows := by
  apply GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable (yoneda.obj C)
    (J := Scheme.fppfTopology.over Y)
  choose Z q hq eq hmem using hS
  let 𝒰 : Wt.left.OpenCover := {
    I₀ := Wt.left
    X z := (Z z).left
    f z := (q z).left
    mem₀ := by
      rw [Scheme.presieve₀_mem_precoverage_iff]
      exact ⟨fun z => ⟨z, hmem z⟩, hq⟩ }
  have hm : Sieve.ofArrows Z q ∈ Scheme.fppfTopology.over Y Wt := by
    rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
    exact (Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage) _
      𝒰.mem_grothendieckTopology
  apply (Scheme.fppfTopology.over Y).superset_covering ?_ hm
  rw [Sieve.ofArrows, Sieve.generate_le_iff, Presieve.ofArrows_le_iff]
  exact eq

theorem openSieve_hom_ext {C : Over Y} (S : Sieve Wt)
    (hS : ∀ z : Wt.left, ∃ (U : Over Y) (q : U ⟶ Wt), IsOpenImmersion q.left ∧ S q ∧
      z ∈ Set.range q.left) {x y : Wt ⟶ C}
    (h : ∀ {U : Over Y} (p : U ⟶ Wt), S p → p ≫ x = p ≫ y) : x = y :=
  (openSieve_isSheafFor C S hS).isSeparatedFor.ext fun _ p hp => h p hp

/-- Values on the arrows of such a sieve, compatible with restriction, glue
uniquely. -/
theorem openSieve_existsUnique {C : Over Y} (S : Sieve Wt)
    (hS : ∀ z : Wt.left, ∃ (U : Over Y) (q : U ⟶ Wt), IsOpenImmersion q.left ∧ S q ∧
      z ∈ Set.range q.left)
    (v : ∀ {U : Over Y} (p : U ⟶ Wt), S p → (U ⟶ C))
    (hv : ∀ {U U' : Over Y} (p : U ⟶ Wt) (q : U' ⟶ U) (hp : S p),
      q ≫ v p hp = v (q ≫ p) (S.downward_closed hp q)) :
    ∃! x : Wt ⟶ C, ∀ {U : Over Y} (p : U ⟶ Wt) (hp : S p), p ≫ x = v p hp := by
  let s : Presieve.FamilyOfElements (yoneda.obj C) S.arrows := fun _ p hp => v p hp
  have hs : s.Compatible := by
    apply (Presieve.compatible_iff_sieveCompatible _).mpr
    intro U U' p q hp
    exact (hv p q hp).symm
  have hsh := openSieve_isSheafFor C S hS
  refine ⟨hsh.amalgamate s hs, fun p hp => hsh.valid_glue hs p hp, fun y hy => ?_⟩
  exact openSieve_hom_ext S hS fun p hp => (hy p hp).trans (hsh.valid_glue hs p hp).symm

end OpenDescent

theorem range_ι_comp_subset {Z Z' : Scheme.{u}} (O : Z.Opens) (f : Z ⟶ Z') (T : Z'.Opens)
    (h : O ≤ f ⁻¹ᵁ T) : Set.range (O.ι ≫ f) ⊆ T := by
  rintro _ ⟨x, rfl⟩
  rw [Scheme.Hom.comp_apply, Scheme.Opens.ι_apply]
  exact h x.2

/-- A frame of the line bundle on every test whose image lies in a chosen
trivializing open. -/
def rangeFrame {Z : Over X.left} (y : X.left) (hZ : Set.range Z.hom ⊆ D.trivializingOpen y) :
    LineFrame D Z :=
  (localFrame D y).restrict (Over.homMk (IsOpenImmersion.lift (D.trivializingOpen y).ι Z.hom
    (by simpa using hZ)) (IsOpenImmersion.lift_fac _ _ _))

section Adapted

variable {C : Over X.left} {A : Over B}

/-- Line frames near the irregular points of a parameter: the opens cover the
complement of the regular open, and two different ones meet only inside it. -/
structure AdaptedFrames (rs : C.left.Opens) (a : Parameter X C A) (D : LineBundle X.left) where
  index : Type u
  W : index → (family X A).left.Opens
  frame : ∀ i, LineFrame D ((Over.map (family X A).hom).obj (Over.mk (W i).ι))
  cover : ∀ y, y ∉ regularOpen X rs a → ∃ i, y ∈ W i
  disjoint : ∀ i j, i ≠ j → W i ⊓ W j ≤ regularOpen X rs a

namespace AdaptedFrames

variable {rs : C.left.Opens} {a : Parameter X C A} {D} (Fr : AdaptedFrames rs a D)

/-- Tests on which a frame is prescribed: regular framed tests, and tests
inside one of the chosen opens. -/
def Admissible (U : Over (family X A).left) : Prop :=
  (Set.range U.hom ⊆ regularOpen X rs a ∧
      Nonempty (LineFrame D ((Over.map (family X A).hom).obj U))) ∨
    ∃ i, Set.range U.hom ⊆ Fr.W i

omit [Finite I] in
theorem range_subset {U U' : Over (family X A).left} (q : U' ⟶ U) :
    Set.range U'.hom ⊆ Set.range U.hom := by
  rintro _ ⟨x, rfl⟩
  exact ⟨q.left x, by rw [← Scheme.Hom.comp_apply, Over.w q]⟩

omit [Finite I] in
theorem admissible_of_hom {U U' : Over (family X A).left} (q : U' ⟶ U) (hU : Fr.Admissible U) :
    Fr.Admissible U' := by
  rcases hU with ⟨hreg, ⟨e⟩⟩ | ⟨i, hi⟩
  · exact Or.inl ⟨(range_subset q).trans hreg, ⟨e.restrict ((Over.map (family X A).hom).map q)⟩⟩
  · exact Or.inr ⟨i, (range_subset q).trans hi⟩

/-- The sieve of admissible tests. -/
def sieve (V : Over (family X A).left) : Sieve V where
  arrows U _ := Fr.Admissible U
  downward_closed hU q := Fr.admissible_of_hom q hU

omit [Finite I] in
theorem sieve_covers (V : Over (family X A).left) (v : V.left) :
    ∃ (U : Over (family X A).left) (q : U ⟶ V), IsOpenImmersion q.left ∧ Fr.sieve V q ∧
      v ∈ Set.range q.left := by
  by_cases hy : V.hom v ∈ regularOpen X rs a
  · let O : V.left.Opens := V.hom ⁻¹ᵁ (regularOpen X rs a ⊓
      (family X A).hom ⁻¹ᵁ D.trivializingOpen ((family X A).hom (V.hom v)))
    refine ⟨Over.mk (O.ι ≫ V.hom), Over.homMk O.ι rfl, inferInstanceAs (IsOpenImmersion O.ι),
      Or.inl ⟨?_, ⟨rangeFrame D ((family X A).hom (V.hom v)) ?_⟩⟩, ?_⟩
    · exact range_ι_comp_subset O V.hom _ fun x hx => hx.1
    · change Set.range ((O.ι ≫ V.hom) ≫ (family X A).hom) ⊆ _
      rw [Category.assoc]
      exact range_ι_comp_subset O _ _ fun x hx => hx.2
    · change v ∈ Set.range O.ι
      rw [Scheme.Opens.range_ι]
      exact ⟨hy, D.mem_trivializingOpen _⟩
  · obtain ⟨i, hi⟩ := Fr.cover (V.hom v) hy
    let O : V.left.Opens := V.hom ⁻¹ᵁ Fr.W i
    refine ⟨Over.mk (O.ι ≫ V.hom), Over.homMk O.ι rfl, inferInstanceAs (IsOpenImmersion O.ι),
      Or.inr ⟨i, range_ι_comp_subset O V.hom _ le_rfl⟩, ?_⟩
    change v ∈ Set.range O.ι
    rw [Scheme.Opens.range_ι]
    exact hi

/-- The frame on a test inside a chosen open. -/
def frameAt (i : Fr.index) {U : Over (family X A).left} (f : U ⟶ Over.mk (Fr.W i).ι) :
    LineFrame D ((Over.map (family X A).hom).obj U) :=
  (Fr.frame i).restrict ((Over.map (family X A).hom).map f)

omit [Finite I] in
theorem hom_ext_ι (i : Fr.index) {U : Over (family X A).left} (f f' : U ⟶ Over.mk (Fr.W i).ι) :
    f = f' := by
  apply Over.OverMorphism.ext
  apply (cancel_mono (Fr.W i).ι).mp
  exact (Over.w f).trans (Over.w f').symm

omit [Finite I] in
theorem frameAt_congr {i j : Fr.index} (hij : i = j) {U : Over (family X A).left}
    (f : U ⟶ Over.mk (Fr.W i).ι) (f' : U ⟶ Over.mk (Fr.W j).ι) : Fr.frameAt i f = Fr.frameAt j f' := by
  subst hij
  rw [Fr.hom_ext_ι i f f']

omit [Finite I] in
theorem frameAt_restrict (i : Fr.index) {U U' : Over (family X A).left}
    (f : U ⟶ Over.mk (Fr.W i).ι) (q : U' ⟶ U) :
    (Fr.frameAt i f).restrict ((Over.map (family X A).hom).map q) = Fr.frameAt i (q ≫ f) := by
  unfold frameAt
  rw [LineFrame.restrict_comp, Functor.map_comp]

/-- The map of a test into a chosen open containing its image. -/
def toOpen (i : Fr.index) {U : Over (family X A).left} (hU : Set.range U.hom ⊆ Fr.W i) :
    U ⟶ Over.mk (Fr.W i).ι :=
  Over.homMk (IsOpenImmersion.lift (Fr.W i).ι U.hom (by simpa using hU))
    (IsOpenImmersion.lift_fac _ _ _)

open scoped Classical in
/-- The prescribed frame on an admissible test: the frame of a chosen open
containing it, and otherwise some frame. -/
def chosen {U : Over (family X A).left} (hU : Fr.Admissible U) :
    LineFrame D ((Over.map (family X A).hom).obj U) :=
  if hi : ∃ i, Set.range U.hom ⊆ Fr.W i then Fr.frameAt hi.choose (Fr.toOpen _ hi.choose_spec)
  else (hU.resolve_right hi).2.some

omit [Finite I] in
/-- Restricting the prescribed frame gives the prescribed frame unless the
smaller test is regular. -/
theorem chosen_restrict {U U' : Over (family X A).left} (q : U' ⟶ U) (hU : Fr.Admissible U)
    (hU' : Fr.Admissible U') :
    Set.range U'.hom ⊆ regularOpen X rs a ∨
      Fr.chosen hU' = (Fr.chosen hU).restrict ((Over.map (family X A).hom).map q) := by
  classical
  by_cases hreg : Set.range U'.hom ⊆ regularOpen X rs a
  · exact Or.inl hreg
  right
  obtain ⟨y, hy, hny⟩ := Set.not_subset.mp hreg
  have hi' : ∃ i, Set.range U'.hom ⊆ Fr.W i := hU'.resolve_left fun h => hreg h.1
  have hi : ∃ i, Set.range U.hom ⊆ Fr.W i :=
    hU.resolve_left fun h => hreg ((range_subset q).trans h.1)
  have heq : hi.choose = hi'.choose := by
    by_contra hne
    exact hny (Fr.disjoint _ _ hne ⟨hi.choose_spec (range_subset q hy), hi'.choose_spec hy⟩)
  unfold chosen
  rw [dite_eq_left hi, dite_eq_left hi', frameAt_restrict]
  exact Fr.frameAt_congr heq.symm _ _

end AdaptedFrames

end Adapted

namespace RegularTorusFrame

/-- Regard a frame as a regular frame when its base lies in the regular open. -/
def narrow {C T Z : Over X.left} {rs : C.left.Opens} {π : T ⟶ C} {V : Over C.left}
    (F : RegularTorusFrame ⊤ π Z V) (hV : Set.range V.hom ⊆ rs) : RegularTorusFrame rs π Z V where
  b := F.b
  w := F.w
  toral := F.toral
  regular := hV
  outer := F.outer

omit [Finite I] in
theorem restrict_restrict {C T Z : Over X.left} {rs : C.left.Opens} {π : T ⟶ C}
    {V V' V'' : Over C.left} (F : RegularTorusFrame rs π Z V) (f : V' ⟶ V) (f' : V'' ⟶ V') :
    (F.restrict f).restrict f' = F.restrict (f' ≫ f) :=
  ext_fields (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm

/-- Restriction commutes with the Weyl and outer translation of a frame. -/
theorem move_restrict (W : Tw.Weyl) (Z : DeckSections P W.group (weylAction act))
    {V V' : Over (E.twistedBase D).left} (F : RegularTorusFrame ⊤ (E.twistedCover D) P V)
    (f : V' ⟶ V) (q : R.weylGroup ⋊[weylAction act] Θ) :
    (F.move Z (W.twistedAction E D) (W.twistedAction_invariant E D) q).restrict f =
      (F.restrict f).move Z (W.twistedAction E D) (W.twistedAction_invariant E D) q := by
  let i := (Over.map (E.twistedBase D).hom).map f
  have ho : (F.restrict f).outerPoint = i ≫ F.outerPoint := Over.OverMorphism.ext rfl
  have ht : (F.restrict f).toralPoint = i ≫ F.toralPoint := Over.OverMorphism.ext rfl
  apply ext_fields
  · change f.left ≫ ((W.twistedAction E D).act (F.outerPoint ≫ Z.coord q.left⁻¹)
        F.toralPoint).left =
      ((W.twistedAction E D).act ((F.restrict f).outerPoint ≫ Z.coord q.left⁻¹)
        (F.restrict f).toralPoint).left
    rw [ho, ht, Category.assoc, ← SchemeAction.naturality]
    rfl
  · change f.left ≫ (F.outerPoint ≫ (Z.deck q.right⁻¹).asIso.hom).left =
      ((F.restrict f).outerPoint ≫ (Z.deck q.right⁻¹).asIso.hom).left
    rw [ho]
    rfl

end RegularTorusFrame

theorem framedTop_congr {V : Over (E.twistedBase D).left}
    {F F' : RegularTorusFrame ⊤ (E.twistedCover D) P V}
    {e e' : LineFrame D ((Over.map (E.twistedBase D).hom).obj V)}
    {g g' : V ⟶ (h.commGroup Ld Qd).X} (hF : F = F') (he : e = e') (hg : g = g') :
    framedTop s E D u h F e g = framedTop s E D u h F' e' g' := by
  subst hF he hg
  rfl

section Regular

variable (he : u.Regular) (hd : CameralDilationStatement.{u,v,w,z})
  (ht : TwistedTorusChartStatement.{u,v,w,z})
  (hs : ∀ Z : Over X.left, Function.Bijective fun t : Z ⟶ P => ρ.F.map t.op s) (W : Tw.Weyl)

include he hd ht hs W

/-- Over the regular open the evaluation does not depend on the line frame. -/
theorem framedTop_indep {V : Over (E.twistedBase D).left}
    (F : RegularTorusFrame ⊤ (E.twistedCover D) P V) (hV : Set.range V.hom ⊆ E.twistedRegular D)
    (e e' : LineFrame D ((Over.map (E.twistedBase D).hom).obj V)) :
    framedTop s E D u h F e = framedTop s E D u h F e' :=
  MonoidHom.ext fun g => (framedTop_widen s E D u h he hd ht hs W (F.narrow hV) e g).trans
    (framedTop_widen s E D u h he hd ht hs W (F.narrow hV) e' g).symm

theorem framedTop_congr_regular {V : Over (E.twistedBase D).left}
    {F F' : RegularTorusFrame ⊤ (E.twistedCover D) P V} (hV : Set.range V.hom ⊆ E.twistedRegular D)
    (e e' : LineFrame D ((Over.map (E.twistedBase D).hom).obj V))
    {g g' : V ⟶ (h.commGroup Ld Qd).X} (hF : F = F') (hg : g = g') :
    framedTop s E D u h F e g = framedTop s E D u h F' e' g' := by
  subst hF hg
  exact DFunLike.congr_fun (framedTop_indep s E D u h he hd ht hs W F hV e e') g

end Regular

section UnitDescent

variable {Y : Scheme.{u}} {V : Over Y}

omit [Finite I] in
/-- Character-valued units on the arrows of a sieve containing open immersions
that cover the test, compatible with restriction, glue uniquely. -/
theorem units_existsUnique (S : Sieve V)
    (hS : ∀ z : V.left, ∃ (U : Over Y) (q : U ⟶ V), IsOpenImmersion q.left ∧ S q ∧
      z ∈ Set.range q.left)
    (φ : ∀ {U : Over Y} (p : U ⟶ V), S p → (Multiplicative M →* Γ(U.left, ⊤)ˣ))
    (hφ : ∀ {U U' : Over Y} (p : U ⟶ V) (q : U' ⟶ U) (hp : S p),
      (Units.map q.left.appTop.hom.toMonoidHom).comp (φ p hp) =
        φ (q ≫ p) (S.downward_closed hp q)) :
    ∃! ψ : Multiplicative M →* Γ(V.left, ⊤)ˣ, ∀ {U : Over Y} (p : U ⟶ V) (hp : S p),
      (Units.map p.left.appTop.hom.toMonoidHom).comp ψ = φ p hp := by
  obtain ⟨x, hx, hu⟩ := openSieve_existsUnique (C := (diagonalizable Y M).X) S hS
    (fun p hp => (RelativeMultiplicativeType.pointsEquiv Y M _).symm (φ p hp))
    (fun p q hp => by
      apply (RelativeMultiplicativeType.pointsEquiv Y M _).injective
      rw [RelativeMultiplicativeType.pointsEquiv_comp, MulEquiv.apply_symm_apply,
        MulEquiv.apply_symm_apply]
      exact hφ p q hp)
  refine ⟨RelativeMultiplicativeType.pointsEquiv Y M V x, fun p hp => ?_, fun ψ hψ => ?_⟩
  · rw [← RelativeMultiplicativeType.pointsEquiv_comp, hx p hp, MulEquiv.apply_symm_apply]
  · rw [← MulEquiv.apply_symm_apply (RelativeMultiplicativeType.pointsEquiv Y M V) ψ]
    congr 1
    apply hu
    intro U p hp
    apply (RelativeMultiplicativeType.pointsEquiv Y M U).injective
    rw [RelativeMultiplicativeType.pointsEquiv_comp, MulEquiv.apply_symm_apply,
      MulEquiv.apply_symm_apply]
    exact hψ p hp

omit [Finite I] in
/-- Character-valued units agreeing on the arrows of such a sieve are equal. -/
theorem units_ext (S : Sieve V)
    (hS : ∀ z : V.left, ∃ (U : Over Y) (q : U ⟶ V), IsOpenImmersion q.left ∧ S q ∧
      z ∈ Set.range q.left)
    {ψ ψ' : Multiplicative M →* Γ(V.left, ⊤)ˣ}
    (hψ : ∀ {U : Over Y} (p : U ⟶ V), S p →
      (Units.map p.left.appTop.hom.toMonoidHom).comp ψ =
        (Units.map p.left.appTop.hom.toMonoidHom).comp ψ') : ψ = ψ' := by
  apply (RelativeMultiplicativeType.pointsEquiv Y M V).symm.injective
  apply openSieve_hom_ext S hS
  intro U p hp
  apply (RelativeMultiplicativeType.pointsEquiv Y M U).injective
  rw [RelativeMultiplicativeType.pointsEquiv_comp, RelativeMultiplicativeType.pointsEquiv_comp,
    MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
  exact hψ p hp

omit [Finite I] in
theorem units_map_comp {U U' U'' : Over Y} (p : U' ⟶ U) (q : U'' ⟶ U') :
    (Units.map q.left.appTop.hom.toMonoidHom).comp (Units.map p.left.appTop.hom.toMonoidHom) =
      Units.map (q ≫ p).left.appTop.hom.toMonoidHom := by
  ext x
  simp

end UnitDescent

omit [Finite I] in
theorem range_subset_regular {C : Over X.left} {rs : C.left.Opens} {A : Over B}
    {a : Parameter X C A} {U : Over (family X A).left}
    (hU : Set.range U.hom ⊆ regularOpen X rs a) :
    Set.range ((Over.map a.left).obj U).hom ⊆ rs := by
  rintro _ ⟨x, rfl⟩
  have hx := hU ⟨x, rfl⟩
  change (U.hom ≫ a.left) x ∈ rs
  rw [Scheme.Hom.comp_apply]
  exact hx

/-- A test over the curve read over `X` through the parameter is the same test
read directly over `X`. -/
def parameterOver {C : Over X.left} {A : Over B} (a : Parameter X C A)
    (U : Over (family X A).left) :
    (Over.map C.hom).obj ((Over.map a.left).obj U) ⟶ (Over.map (family X A).hom).obj U :=
  Over.homMk (𝟙 _) (by
    change 𝟙 _ ≫ U.hom ≫ (family X A).hom = (U.hom ≫ a.left) ≫ C.hom
    rw [Category.id_comp, Category.assoc, Over.w a])

omit [Finite I] in
theorem parameterOver_naturality {C : Over X.left} {A : Over B} (a : Parameter X C A)
    {U U' : Over (family X A).left} (q : U' ⟶ U) :
    (Over.map C.hom).map ((Over.map a.left).map q) ≫ parameterOver a U =
      parameterOver a U' ≫ (Over.map (family X A).hom).map q :=
  Over.OverMorphism.ext (by simp [parameterOver])

/-- The change of characters by a Weyl and outer translation of frames. -/
def charMove (q : R.weylGroup ⋊[weylAction act] Θ) : Multiplicative M →* Multiplicative M where
  toFun m := Multiplicative.ofAdd ((weylLift act q).weightEquiv (Multiplicative.toAdd m))
  map_one' := by simp
  map_mul' x y := by simp

section Glue

variable {A : Over B} {a : Parameter X (E.twistedBase D) A}
  (Fr : AdaptedFrames (E.twistedRegular D) a D)

namespace AdaptedFrames

/-- The evaluation on an admissible test in its prescribed line frame. -/
def localHom {V : Over (family X A).left}
    (F : RegularTorusFrame ⊤ (E.twistedCover D) P ((Over.map a.left).obj V))
    (g : V ⟶ (centralizer X (h.commGroup Ld Qd) a).X) {U : Over (family X A).left} (p : U ⟶ V)
    (hp : Fr.Admissible U) : Multiplicative M →* Γ(U.left, ⊤)ˣ :=
  framedTop s E D u h (F.restrict ((Over.map a.left).map p))
    ((Fr.chosen hp).restrict (parameterOver a U))
    (GroupScheme.baseChangePointsEquiv a.left (h.commGroup Ld Qd).toGrp U (p ≫ g))

theorem localHom_one {V : Over (family X A).left}
    (F : RegularTorusFrame ⊤ (E.twistedCover D) P ((Over.map a.left).obj V))
    {U : Over (family X A).left} (p : U ⟶ V) (hp : Fr.Admissible U) :
    Fr.localHom s E D u h F 1 p hp = 1 := by
  unfold localHom
  rw [MonObj.comp_one, map_one, map_one]

theorem localHom_mul {V : Over (family X A).left}
    (F : RegularTorusFrame ⊤ (E.twistedCover D) P ((Over.map a.left).obj V))
    (g g' : V ⟶ (centralizer X (h.commGroup Ld Qd) a).X) {U : Over (family X A).left}
    (p : U ⟶ V) (hp : Fr.Admissible U) :
    Fr.localHom s E D u h F (g * g') p hp =
      Fr.localHom s E D u h F g p hp * Fr.localHom s E D u h F g' p hp := by
  unfold localHom
  rw [MonObj.comp_mul, map_mul, map_mul]

theorem localHom_comp {V V' : Over (family X A).left}
    (F : RegularTorusFrame ⊤ (E.twistedCover D) P ((Over.map a.left).obj V))
    (g : V ⟶ (centralizer X (h.commGroup Ld Qd) a).X) (f : V' ⟶ V)
    {U : Over (family X A).left} (p : U ⟶ V') (hp : Fr.Admissible U) :
    Fr.localHom s E D u h (F.restrict ((Over.map a.left).map f)) (f ≫ g) p hp =
      Fr.localHom s E D u h F g (p ≫ f) hp :=
  framedTop_congr s E D u h
    (RegularTorusFrame.ext_fields (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm) rfl
    (congrArg _ (Category.assoc p f g).symm)

section Eval

variable (he : u.Regular) (hd : CameralDilationStatement.{u,v,w,z})
  (ht : TwistedTorusChartStatement.{u,v,w,z})
  (hs : ∀ Z : Over X.left, Function.Bijective fun t : Z ⟶ P => ρ.F.map t.op s) (W : Tw.Weyl)

include he hd ht hs W

/-- The evaluations on admissible tests are compatible with restriction. -/
theorem localHom_restrict {V : Over (family X A).left}
    (F : RegularTorusFrame ⊤ (E.twistedCover D) P ((Over.map a.left).obj V))
    (g : V ⟶ (centralizer X (h.commGroup Ld Qd) a).X) {U U' : Over (family X A).left}
    (p : U ⟶ V) (q : U' ⟶ U) (hp : Fr.Admissible U) (hq : Fr.Admissible U') :
    (Units.map q.left.appTop.hom.toMonoidHom).comp (Fr.localHom s E D u h F g p hp) =
      Fr.localHom s E D u h F g (q ≫ p) hq := by
  let qa := (Over.map a.left).map q
  have key := framedTop_restrict s E D u h (F.restrict ((Over.map a.left).map p)) qa
    ((Fr.chosen hp).restrict (parameterOver a U))
    (GroupScheme.baseChangePointsEquiv a.left (h.commGroup Ld Qd).toGrp U (p ≫ g))
  have hF : (F.restrict ((Over.map a.left).map p)).restrict qa =
      F.restrict ((Over.map a.left).map (q ≫ p)) :=
    RegularTorusFrame.ext_fields (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm
  have hg : qa ≫ GroupScheme.baseChangePointsEquiv a.left (h.commGroup Ld Qd).toGrp U (p ≫ g) =
      GroupScheme.baseChangePointsEquiv a.left (h.commGroup Ld Qd).toGrp U' ((q ≫ p) ≫ g) :=
    (GroupScheme.baseChangePointsEquiv_naturality a.left _ q (p ≫ g)).symm.trans
      (congrArg _ (Category.assoc q p g).symm)
  refine key.symm.trans ?_
  rcases Fr.chosen_restrict q hp hq with hreg | hc
  · exact framedTop_congr_regular s E D u h he hd ht hs W (range_subset_regular hreg) _ _ hF hg
  · refine framedTop_congr s E D u h hF ?_ hg
    refine (LineFrame.restrict_comp _ _ _).trans ?_
    refine (congrArg (fun m => (Fr.chosen hp).restrict m) (parameterOver_naturality a q)).trans ?_
    refine (LineFrame.restrict_comp _ _ _).symm.trans ?_
    exact congrArg (fun e => e.restrict (parameterOver a U')) hc.symm

/-- The global evaluation, glued from the evaluations on admissible tests. -/
def globalHom {V : Over (family X A).left}
    (F : RegularTorusFrame ⊤ (E.twistedCover D) P ((Over.map a.left).obj V))
    (g : V ⟶ (centralizer X (h.commGroup Ld Qd) a).X) : Multiplicative M →* Γ(V.left, ⊤)ˣ :=
  (units_existsUnique (Fr.sieve V) (Fr.sieve_covers V)
    (fun p hp => Fr.localHom s E D u h F g p hp)
    (fun p q hp => Fr.localHom_restrict s E D u h he hd ht hs W F g p q hp _)).exists.choose

theorem globalHom_spec {V : Over (family X A).left}
    (F : RegularTorusFrame ⊤ (E.twistedCover D) P ((Over.map a.left).obj V))
    (g : V ⟶ (centralizer X (h.commGroup Ld Qd) a).X) {U : Over (family X A).left}
    (p : U ⟶ V) (hp : Fr.Admissible U) :
    (Units.map p.left.appTop.hom.toMonoidHom).comp (Fr.globalHom s E D u h he hd ht hs W F g) =
      Fr.localHom s E D u h F g p hp :=
  (units_existsUnique (Fr.sieve V) (Fr.sieve_covers V)
    (fun p hp => Fr.localHom s E D u h F g p hp)
    (fun p q hp => Fr.localHom_restrict s E D u h he hd ht hs W F g p q hp _)).exists.choose_spec
    p hp

/-- The evaluation of the line twisted group in all frames along the
parameter. -/
def evaluation : TorusEvaluation X (E.twistedCover D) P (h.commGroup Ld Qd) M a where
  ev {V} F :=
    { toFun := fun g => Fr.globalHom s E D u h he hd ht hs W F g
      map_one' := units_ext (Fr.sieve V) (Fr.sieve_covers V) fun p hp => by
        refine (Fr.globalHom_spec s E D u h he hd ht hs W F 1 p hp).trans ?_
        rw [Fr.localHom_one, MonoidHom.comp_one]
      map_mul' := fun g g' => units_ext (Fr.sieve V) (Fr.sieve_covers V) fun p hp => by
        refine (Fr.globalHom_spec s E D u h he hd ht hs W F (g * g') p hp).trans ?_
        rw [MonoidHom.comp_mul, Fr.globalHom_spec s E D u h he hd ht hs W F g p hp,
          Fr.globalHom_spec s E D u h he hd ht hs W F g' p hp, Fr.localHom_mul] }
  natural {V V'} F f g χ := by
    have hh : Fr.globalHom s E D u h he hd ht hs W (F.restrict ((Over.map a.left).map f))
        (f ≫ g) = (Units.map f.left.appTop.hom.toMonoidHom).comp
          (Fr.globalHom s E D u h he hd ht hs W F g) := by
      apply units_ext (Fr.sieve V') (Fr.sieve_covers V')
      intro U p hp
      refine (Fr.globalHom_spec s E D u h he hd ht hs W _ _ p hp).trans ?_
      rw [← MonoidHom.comp_assoc, units_map_comp,
        Fr.globalHom_spec s E D u h he hd ht hs W F g (p ≫ f) hp]
      exact Fr.localHom_comp s E D u h F g f p hp
    exact DFunLike.congr_fun hh (Multiplicative.ofAdd χ)

theorem evaluation_ev {V : Over (family X A).left}
    (F : RegularTorusFrame ⊤ (E.twistedCover D) P ((Over.map a.left).obj V))
    (g : V ⟶ (centralizer X (h.commGroup Ld Qd) a).X) :
    (Fr.evaluation s E D u h he hd ht hs W).ev F g = Fr.globalHom s E D u h he hd ht hs W F g :=
  rfl

/-- On regular frames the global evaluation is the line twisted regular chart. -/
theorem evaluation_extends :
    (Fr.evaluation s E D u h he hd ht hs W).Extends (cameralLineChart s u he E h hd ht hs W D) := by
  intro V F g
  apply units_ext (Fr.sieve V) (Fr.sieve_covers V)
  intro U p hp
  refine (Fr.globalHom_spec s E D u h he hd ht hs W F.widen g p hp).trans ?_
  refine (framedTop_widen s E D u h he hd ht hs W (F.restrict ((Over.map a.left).map p)) _ _).trans ?_
  rw [GroupScheme.baseChangePointsEquiv_naturality]
  exact MonoidHom.ext fun χ =>
    (cameralLineChart s u he E h hd ht hs W D).natural F _ _ (Multiplicative.toAdd χ)

/-- The global evaluation follows the Weyl and outer translation of frames. -/
theorem evaluation_respectsDeck :
    (Fr.evaluation s E D u h he hd ht hs W).RespectsDeck act (W.deckSections s hs)
      (W.twistedAction E D) (W.twistedAction_invariant E D) := by
  intro V F q g χ
  have hh : Fr.globalHom s E D u h he hd ht hs W
      (F.move (W.deckSections s hs) (W.twistedAction E D) (W.twistedAction_invariant E D) q) g =
      (Fr.globalHom s E D u h he hd ht hs W F g).comp (charMove q) := by
    apply units_ext (Fr.sieve V) (Fr.sieve_covers V)
    intro U p hp
    refine (Fr.globalHom_spec s E D u h he hd ht hs W _ g p hp).trans ?_
    rw [← MonoidHom.comp_assoc, Fr.globalHom_spec s E D u h he hd ht hs W F g p hp]
    refine (framedTop_congr s E D u h (RegularTorusFrame.move_restrict E D W _ F _ q) rfl rfl).trans ?_
    exact MonoidHom.ext fun m => framedTop_move s E D u h hs W _ _ q _ (Multiplicative.toAdd m)
  exact DFunLike.congr_fun hh (Multiplicative.ofAdd χ)

end Eval

end AdaptedFrames

end Glue

end Langlands.Ngo.Hitchin
