import Langlands.Ngo.Hitchin.TwistedTorusChart
import Langlands.Ngo.Hitchin.TwistedStabilizer
import Langlands.GroupScheme.Torus.RelativeDiagonalizableHomLocality

/-! # Descent of the regular torus chart through a line bundle twist -/

noncomputable section
set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite
open Langlands.AlgebraicGeometry.Picard Langlands.GroupScheme Langlands.GroupScheme.ActionStabilizer
open Langlands.GroupScheme.RelativeMultiplicativeType
open scoped CategoryTheory.MonObj CategoryTheory.Obj

universe u v w z

namespace Langlands.Ngo.Hitchin
namespace TorusChartDescent

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable {B : Scheme.{u}} {X : Over B} {C T P : Over X.left} {rs : C.left.Opens}
  {π : T ⟶ C} {V V' : Over C.left} {M : Type u} [AddCommGroup M]
  {J : CommGroupScheme C.left}

private lemma frame_ext {F G : RegularTorusFrame rs π P V} (hb : F.b = G.b) (hw : F.w = G.w) :
    F = G := by
  cases F
  cases G
  congr

private lemma pull (H : RegularTorusChart rs π P J M)
    (F : RegularTorusFrame rs π P V) (F' : RegularTorusFrame rs π P V')
    (g : V ⟶ J.X) (g' : V' ⟶ J.X) (f : V'.left ⟶ V.left)
    (hb : F'.b = f ≫ F.b) (hw : F'.w = f ≫ F.w) (hg : g'.left = f ≫ g.left) :
    H.ev F' g' = (Units.map f.appTop.hom.toMonoidHom).comp (H.ev F g) := by
  let i : V' ⟶ V := Over.homMk f (by rw [← F.toral, ← Category.assoc, ← hb, F'.toral])
  have he : F' = F.restrict i := frame_ext hb hw
  have hj : g' = i ≫ g := Over.OverMorphism.ext hg
  rw [he, hj]
  apply MonoidHom.ext
  intro m
  exact H.natural F i g m.toAdd

private lemma scale {τ : Dilation T} {δ : Dilation C}
    {σ : Dilation ((Over.map C.hom).obj J.X)}
    (H : RegularTorusChart rs π P J M) (hd : H.RespectsDilation τ δ σ)
    {Z : Over X.left} (c c' : Z ⟶ C) (r : Γ(Z.left, ⊤)ˣ)
    (F : RegularTorusFrame rs π P (Over.mk c.left))
    (F' : RegularTorusFrame rs π P (Over.mk c'.left))
    (g : Over.mk c.left ⟶ J.X) (g' : Over.mk c'.left ⟶ J.X)
    (b : Z ⟶ T) (j : Z ⟶ (Over.map C.hom).obj J.X)
    (hb : F.b = b.left) (hj : g.left = j.left)
    (hc : c' = δ.act r c) (hb' : F'.b = (τ.act r b).left)
    (hw : F'.w = F.w) (hj' : g'.left = (σ.act r j).left) :
    H.ev F' g' = H.ev F g := by
  subst c'
  rcases Z with ⟨S, _, t⟩
  rcases c with ⟨c, _, hc⟩
  change S ⟶ X.left at t
  change S ⟶ C.left at c
  have ht : c ≫ C.hom = t := hc
  subst t
  have he : F.toralPoint = b := Over.OverMorphism.ext hb
  have hk : (Over.map C.hom).map g = j := Over.OverMorphism.ext hj
  refine hd F r F' g g' ?_ hw ?_
  · rw [he]; exact hb'
  · rw [hk]; exact hj'

section Coordinate

variable {δ : Dilation C} {σ : Dilation ((Over.map C.hom).obj J.X)}
  (h : GroupDilation J.toGrp δ σ) {D : LineBundle X.left}
  (L : LineTwist σ D) (Q : LineTwist δ D) (Z : Over Q.bundle.left)
  (e : LineFrame D ((Over.map Q.bundle.hom).obj Z))

private lemma coord_total (g : Z ⟶ (h.group L Q).X) :
    (h.coord L Q Z (𝟙 _) e g).left = (L.chart e (h.total L Q Z g)).left := by
  rw [h.coord_left, Category.id_comp (h.total L Q Z g)]

/-- The total-space chart restricts to a bijection on the prescribed fibre. -/
private lemma coord_bijective : Function.Bijective (h.coord L Q Z (𝟙 _) e) := by
  constructor
  · intro i j hij
    have he := congrArg Over.Hom.left hij
    rw [coord_total, coord_total] at he
    have ht := (L.chart e).injective (Over.OverMorphism.ext he)
    have ht' := congrArg Over.Hom.left ht
    exact Over.OverMorphism.ext ht'
  · intro j
    let c := Q.chart e (𝟙 _ ≫ basePoint Z)
    let t := totalPoint (J := J.toGrp) c j
    let x := (L.chart e).symm t
    have hx : L.chart e x = t := (L.chart e).apply_symm_apply _
    have hp : x ≫ Dilation.Equivariant.map h.overBase L Q = basePoint Z := by
      apply (Q.chart e).injective
      rw [Dilation.Equivariant.map_chart h.overBase L Q, hx]
      have ht : t ≫ basePoint J.X = c := Over.OverMorphism.ext j.w
      rw [ht]
      unfold c
      rw [Category.id_comp]
    have hp' := congrArg Over.Hom.left hp
    let g : Z ⟶ (h.group L Q).X := Over.homMk x.left hp'
    have hg : h.total L Q Z g = x := Over.OverMorphism.ext rfl
    refine ⟨g, Over.OverMorphism.ext ?_⟩
    rw [coord_total, hg, hx]
    rfl

end Coordinate

/-! A natural equivalence on tests with a line frame extends in both directions. -/

private lemma restrict_comp (F : RegularTorusFrame rs π P V) (p : V' ⟶ V)
    {U : Over C.left} (q : U ⟶ V') : (F.restrict p).restrict q = F.restrict (q ≫ p) := by
  apply frame_ext <;> simp only [RegularTorusFrame.restrict, Over.comp_left, Category.assoc]

private lemma restrict_id (F : RegularTorusFrame rs π P V) : F.restrict (𝟙 V) = F := by
  apply frame_ext <;> simp only [RegularTorusFrame.restrict, Over.id_left, Category.id_comp]

section Glue

variable {L : LineBundle C.left} {G : GroupScheme C.left}
  (l : ∀ {V : Over C.left}, RegularTorusFrame rs π P V → LineFrame L V →
    ((V ⟶ J.X) ≃* (V ⟶ G.X)))
  (hl : ∀ {V V' : Over C.left} (F : RegularTorusFrame rs π P V) (p : V' ⟶ V)
    (e : LineFrame L V) (e' : LineFrame L V') (g : V ⟶ J.X),
    p ≫ l F e g = l (F.restrict p) e' (p ≫ g))

include hl in
private lemma glue_exists (F : RegularTorusFrame rs π P V) (g : V ⟶ J.X) :
    ∃! x : V ⟶ G.X, ∀ {U : Over C.left} (p : U ⟶ V) (e : LineFrame L U),
      p ≫ x = l (F.restrict p) e (p ≫ g) := by
  apply LineFrame.existsUnique_descend L (fun p e => l (F.restrict p) e (p ≫ g))
  intro U U' p q e e'
  rw [hl _ _ _ e', restrict_comp, Category.assoc]

/-- Glue the images of points, and obtain preimages by gluing in the other direction. -/
private def glue (F : RegularTorusFrame rs π P V) : (V ⟶ J.X) ≃* (V ⟶ G.X) := by
  let g : (V ⟶ J.X) → (V ⟶ G.X) := fun j => (glue_exists l hl F j).choose
  have hg (j : V ⟶ J.X) {U : Over C.left} (p : U ⟶ V) (e : LineFrame L U) :
      p ≫ g j = l (F.restrict p) e (p ≫ j) := (glue_exists l hl F j).choose_spec.1 p e
  have hinj : Function.Injective g := by
    intro i j hij
    apply LineFrame.hom_ext L
    intro U p e
    apply (l (F.restrict p) e).injective
    rw [← hg, ← hg, hij]
  have hsurj : Function.Surjective g := by
    intro x
    obtain ⟨j, hj, _⟩ := LineFrame.existsUnique_descend L
      (fun p e => (l (F.restrict p) e).symm (p ≫ x)) (by
        intro U U' p q e e'
        apply (l (F.restrict (q ≫ p)) e').injective
        rw [MulEquiv.apply_symm_apply, ← restrict_comp, ← hl _ _ e,
          MulEquiv.apply_symm_apply, Category.assoc])
    refine ⟨j, LineFrame.hom_ext L ?_⟩
    intro U p e
    rw [hg _ p e, hj p e, MulEquiv.apply_symm_apply]
  refine { Equiv.ofBijective g ⟨hinj, hsurj⟩ with map_mul' := ?_ }
  intro i j
  change g (i * j) = g i * g j
  apply LineFrame.hom_ext L
  intro U p e
  rw [hg _ p e, MonObj.comp_mul, map_mul, MonObj.comp_mul, hg _ p e, hg _ p e]

private lemma glue_spec (F : RegularTorusFrame rs π P V) (g : V ⟶ J.X) (p : V' ⟶ V)
    (e : LineFrame L V') :
    p ≫ glue l hl F g = l (F.restrict p) e (p ≫ g) :=
  (glue_exists l hl F g).choose_spec.1 p e

private lemma glue_natural (F : RegularTorusFrame rs π P V) (p : V' ⟶ V) (g : V ⟶ J.X) :
    glue l hl (F.restrict p) (p ≫ g) = p ≫ glue l hl F g := by
  apply LineFrame.hom_ext L
  intro U q e
  rw [← Category.assoc q p, glue_spec l hl _ _ q e, glue_spec l hl _ _ (q ≫ p) e,
    restrict_comp, Category.assoc]

private lemma glue_frame (F : RegularTorusFrame rs π P V) (e : LineFrame L V) (g : V ⟶ J.X) :
    glue l hl F g = l F e g := by
  simpa only [Category.id_comp, restrict_id] using glue_spec l hl F g (𝟙 _) e

end Glue

section Descent

variable {D : LineBundle X.left}

private abbrev onBase (C : Over X.left) (D : LineBundle X.left) :=
  (LineBundle.pullback C.hom).obj D

private def toCurve (e : LineFrame (onBase C D) V) :
    LineFrame D ((Over.map C.hom).obj V) :=
  ((Scheme.Modules.pullbackComp V.hom C.hom).app D.obj).symm ≪≫ e

private def fromCurve (e : LineFrame D ((Over.map C.hom).obj V)) :
    LineFrame (onBase C D) V :=
  (Scheme.Modules.pullbackComp V.hom C.hom).app D.obj ≪≫ e

private lemma toCurve_fromCurve (e : LineFrame D ((Over.map C.hom).obj V)) :
    toCurve (fromCurve e) = e := by
  ext1
  simp [toCurve, fromCurve]

private abbrev Values (M : Type u) [AddCommGroup M] (S : Scheme.{u}) :=
  Multiplicative M →* Γ(S, ⊤)ˣ

variable (ev : ∀ {V : Over C.left}, RegularTorusFrame rs π P V →
    LineFrame D ((Over.map C.hom).obj V) → ((V ⟶ J.X) ≃* Values M V.left))
  (hn : ∀ {V V' : Over C.left} (F : RegularTorusFrame rs π P V) (p : V' ⟶ V)
    (e : LineFrame D ((Over.map C.hom).obj V)) (e' : LineFrame D ((Over.map C.hom).obj V'))
    (g : V ⟶ J.X), ev (F.restrict p) e' (p ≫ g) =
      (Units.map p.left.appTop.hom.toMonoidHom).comp (ev F e g))

private def localMap (F : RegularTorusFrame rs π P V) (e : LineFrame (onBase C D) V) :
    (V ⟶ J.X) ≃* (V ⟶ (diagonalizable C.left M).X) :=
  (ev F (toCurve e)).trans (pointsEquiv C.left M V).symm

include hn in
private lemma localMap_natural (F : RegularTorusFrame rs π P V) (p : V' ⟶ V)
    (e : LineFrame (onBase C D) V) (e' : LineFrame (onBase C D) V') (g : V ⟶ J.X) :
    p ≫ localMap ev F e g = localMap ev (F.restrict p) e' (p ≫ g) := by
  apply (pointsEquiv C.left M V').injective
  rw [pointsEquiv_comp]
  simp only [localMap, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
  exact (hn F p _ _ g).symm

private def descend : RegularTorusChart rs π P J M where
  ev {V} F := (glue (localMap ev) (localMap_natural ev hn) F).trans (pointsEquiv C.left M V)
  natural F p g χ := by
    simp only [MulEquiv.trans_apply, glue_natural, pointsEquiv_naturality]

private lemma descend_spec (F : RegularTorusFrame rs π P V)
    (e : LineFrame D ((Over.map C.hom).obj V)) (g : V ⟶ J.X) :
    (descend ev hn).ev F g = ev F e g := by
  change pointsEquiv C.left M V (glue (localMap ev) (localMap_natural ev hn) F g) = _
  rw [glue_frame (localMap ev) (localMap_natural ev hn) F (fromCurve e)]
  simp only [localMap, MulEquiv.trans_apply, MulEquiv.apply_symm_apply, toCurve_fromCurve]

private lemma unit_ext (D : LineBundle X.left) {x y : Γ(V.left, ⊤)ˣ}
    (he : ∀ {U : Over C.left} (p : U ⟶ V), LineFrame D ((Over.map C.hom).obj U) →
      Units.map p.left.appTop.hom.toMonoidHom x = Units.map p.left.appTop.hom.toMonoidHom y) :
    x = y := by
  apply (Gm.pointsEquiv C.left V).symm.injective
  apply LineFrame.hom_ext (onBase C D)
  intro U p e
  apply (Gm.pointsEquiv C.left U).injective
  rw [Gm.pointsEquiv_naturality, Gm.pointsEquiv_naturality, MulEquiv.apply_symm_apply,
    MulEquiv.apply_symm_apply]
  exact he p (toCurve e)

private lemma unique (D : LineBundle X.left) (K K' : RegularTorusChart rs π P J M)
    (he : ∀ {V : Over C.left} (F : RegularTorusFrame rs π P V),
      LineFrame D ((Over.map C.hom).obj V) → ∀ g : V ⟶ J.X, K.ev F g = K'.ev F g) : K = K' := by
  have hev : @K.ev = @K'.ev := by
    funext V F
    apply MulEquiv.ext
    intro g
    apply MonoidHom.ext
    intro m
    apply unit_ext (C := C) (V := V) D
    intro U p e
    refine (K.natural F p g m.toAdd).symm.trans ?_
    rw [he _ e]
    exact K'.natural F p g m.toAdd
  cases K
  cases K'
  congr

end Descent

private lemma move_restrict {Θ : Type v} [Group Θ] {L : GroupScheme X.left}
    {W : Type w} [Group W] {φ : Θ →* MulAut W}
    (F : RegularTorusFrame rs π P V) (Z : DeckSections P L φ)
    (α : SchemeAction L T) (hπ : α.IsInvariant π) (q : SemidirectProduct W Θ φ) (p : V' ⟶ V) :
    (F.move Z α hπ q).restrict p = (F.restrict p).move Z α hπ q := by
  let i := (Over.map C.hom).map p
  have ho : (F.restrict p).outerPoint = i ≫ F.outerPoint := Over.OverMorphism.ext rfl
  have ht : (F.restrict p).toralPoint = i ≫ F.toralPoint := Over.OverMorphism.ext rfl
  apply frame_ext
  · change (i ≫ α.act (F.outerPoint ≫ Z.coord q.left⁻¹) F.toralPoint).left =
      (α.act ((F.restrict p).outerPoint ≫ Z.coord q.left⁻¹) (F.restrict p).toralPoint).left
    rw [SchemeAction.naturality, ho, ht, Category.assoc]
  · change (i ≫ F.outerPoint ≫ (Z.deck q.right⁻¹).asIso.hom).left =
      ((F.restrict p).outerPoint ≫ (Z.deck q.right⁻¹).asIso.hom).left
    rw [ho, Category.assoc]

attribute [local instance] finite_weylGroup

section Twist

variable {Θ : Type v} [Group Θ] {ρ : EtaleRightTorsor X.left Θ}
  {k : Type u} [CommRing k] {I : Type w} [Finite I] {N : Type z} [AddCommGroup N]
  {R : RootDatum I M N} {f : X.left ⟶ Spec (.of k)} {a : Θ →* R.Aut}
  {A : ToralTwist f ρ a} {d : ToralDilation k R} (E : A.Dilation d) (D : LineBundle X.left)
  {J : CommGroupScheme A.base.bundle.left} {σ : Dilation ((Over.map A.base.bundle.hom).obj J.X)}
  (h : GroupDilation J.toGrp (.ofGm E.baseAction) σ)
  (H : RegularTorusChart A.regular A.cover P J M)
  (hd : H.RespectsDilation (.ofGm E.spaceAction) (.ofGm E.baseAction) σ)
  {V V' : Over (E.twistedBase D).left}

local notation "Q" => scalarTwist (Dilation.ofGm E.baseAction) D
local notation "S" => scalarTwist (Dilation.ofGm E.spaceAction) D
local notation "L" => scalarTwist σ D

/-- Evaluation after reading both the lift and the group point in the same line frame. -/
private def framed (F : RegularTorusFrame (E.twistedRegular D) (E.twistedCover D) P V)
    (e : LineFrame D ((Over.map (E.twistedBase D).hom).obj V)) :
    (V ⟶ (h.commGroup L Q).X) ≃* Values M V.left :=
  (MulEquiv.ofBijective (h.coord L Q V (𝟙 _) e) (coord_bijective h L Q V e)).trans
    (H.ev (F.untwist E D e))

include hd in
private lemma framed_change (F : RegularTorusFrame (E.twistedRegular D) (E.twistedCover D) P V)
    (e e' : LineFrame D ((Over.map (E.twistedBase D).hom).obj V))
    (g : V ⟶ (h.commGroup L Q).X) :
    framed E D h H F e' g = framed E D h H F e g := by
  refine scale H hd ((Q).chart e (𝟙 _ ≫ basePoint V)) ((Q).chart e' (𝟙 _ ≫ basePoint V))
    (e.ratio e') (F.untwist E D e) (F.untwist E D e')
    (h.coord L Q V (𝟙 _) e g) (h.coord L Q V (𝟙 _) e' g)
    ((S).chart e F.toralPoint) ((L).chart e (h.total L Q V g)) rfl (coord_total h L Q V e g)
    ((Q).chart_change e e' _) ?_ rfl ?_
  · exact congrArg Over.Hom.left ((S).chart_change e e' F.toralPoint)
  · rw [coord_total, (L).chart_change e e']

include hd in
private lemma framed_natural (F : RegularTorusFrame (E.twistedRegular D) (E.twistedCover D) P V)
    (p : V' ⟶ V) (e : LineFrame D ((Over.map (E.twistedBase D).hom).obj V))
    (e' : LineFrame D ((Over.map (E.twistedBase D).hom).obj V')) (g : V ⟶ (h.commGroup L Q).X) :
    framed E D h H (F.restrict p) e' (p ≫ g) =
      (Units.map p.left.appTop.hom.toMonoidHom).comp (framed E D h H F e g) := by
  let i := (Over.map (E.twistedBase D).hom).map p
  rw [framed_change E D h H hd _ (e.restrict i) e']
  refine pull H (F.untwist E D e) ((F.restrict p).untwist E D (e.restrict i))
    (h.coord L Q V (𝟙 _) e g) (h.coord L Q V' (𝟙 _) (e.restrict i) (p ≫ g)) p.left ?_ rfl ?_
  · have ht : (F.restrict p).toralPoint = i ≫ F.toralPoint := Over.OverMorphism.ext rfl
    change ((S).chart (e.restrict i) (F.restrict p).toralPoint).left = (i ≫ (S).chart e F.toralPoint).left
    rw [ht, (S).chart_natural]
  · have hg : h.total L Q V' (p ≫ g) = i ≫ h.total L Q V g := Over.OverMorphism.ext rfl
    rw [coord_total, coord_total, hg, ← (L).chart_natural]
    rfl

include hd in
private lemma exists_chart :
    ∃ K : RegularTorusChart (E.twistedRegular D) (E.twistedCover D) P (h.commGroup L Q) M,
      H.IsLineTwist E D h K := by
  refine ⟨descend (framed E D h H) (framed_natural E D h H hd), ?_⟩
  intro U F e g
  exact descend_spec (framed E D h H) (framed_natural E D h H hd) F e g

variable (W : A.Weyl) (Z : DeckSections P W.group (weylAction a))

private lemma untwist_move (F : RegularTorusFrame (E.twistedRegular D) (E.twistedCover D) P V)
    (e : LineFrame D ((Over.map (E.twistedBase D).hom).obj V))
    (q : R.weylGroup ⋊[weylAction a] Θ) :
    (F.move Z (W.twistedAction E D) (W.twistedAction_invariant E D) q).untwist E D e =
      (F.untwist E D e).move Z W.action (fun _ => W.act_cover) q := by
  let c := (Q).chart e (𝟙 _ ≫ basePoint V)
  -- The two structure maps to the curve agree by the base chart.
  let i : (Over.map A.base.bundle.hom).obj (Over.mk c.left) ⟶
      (Over.map (E.twistedBase D).hom).obj V :=
    Over.homMk (𝟙 V.left) ((Category.id_comp _).trans c.w.symm)
  have ho : (F.untwist E D e).outerPoint = i ≫ F.outerPoint :=
    Over.OverMorphism.ext (Category.id_comp F.w).symm
  have ht : (F.untwist E D e).toralPoint = i ≫ (S).chart e F.toralPoint :=
    Over.OverMorphism.ext (Category.id_comp _).symm
  apply frame_ext
  · let w := F.outerPoint ≫ Z.coord q.left⁻¹
    have hx : (S).chart e ((W.twistedAction E D).act w F.toralPoint) =
        W.action.act w ((S).chart e F.toralPoint) := W.twistedAction_chart E D e w F.toralPoint
    change ((S).chart e ((W.twistedAction E D).act w F.toralPoint)).left =
      (W.action.act ((F.untwist E D e).outerPoint ≫ Z.coord q.left⁻¹)
        (F.untwist E D e).toralPoint).left
    rw [hx, ho, ht, Category.assoc, ← SchemeAction.naturality]
    exact (Category.id_comp _).symm
  · rfl

private lemma deck (K : RegularTorusChart (E.twistedRegular D) (E.twistedCover D) P
      (h.commGroup L Q) M) (hk : H.IsLineTwist E D h K)
    (hw : H.RespectsDeck a Z W.action (fun _ => W.act_cover)) :
    K.RespectsDeck a Z (W.twistedAction E D) (W.twistedAction_invariant E D) := by
  intro U F q g χ
  apply unit_ext (C := E.twistedBase D) (V := U) D
  intro U' p e
  refine (K.natural (F.move Z (W.twistedAction E D) (W.twistedAction_invariant E D) q)
    p g χ).symm.trans ?_
  refine Eq.trans ?_ (K.natural F p g ((weylLift a q).weightEquiv χ))
  rw [move_restrict, hk _ e (p ≫ g), hk (F.restrict p) e (p ≫ g), untwist_move E D W Z]
  exact hw _ q _ χ

end Twist
end TorusChartDescent

open TorusChartDescent in
/-- Simultaneous dilation invariance descends the regular torus chart uniquely,
retaining the Weyl and outer change of frame. -/
theorem twistedTorusChart : TwistedTorusChartStatement.{u,v,w,z} := by
  intro B X Θ _ ρ k _ M _ I _ N _ R f a A d E D W P s hs J σ h H hd hw
  obtain ⟨K, hk⟩ := exists_chart E D h H hd
  refine ⟨K, ⟨hk, deck E D h H W (W.deckSections s hs) K hk hw⟩, ?_⟩
  intro K' hK'
  apply unique D
  intro V F e g
  exact (hK'.1 F e g).trans (hk F e g).symm

end Langlands.Ngo.Hitchin
