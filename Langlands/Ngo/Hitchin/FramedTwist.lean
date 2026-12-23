import Langlands.Ngo.Hitchin.HiggsFrameTranslation

/-! # Trivializations and frames on a translated pair -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct.FrameTranslation

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 750000

variable {S : Scheme.{u}} {G H : GroupScheme S} {Z : Over S} [ModObj G.X Z]
  {P Q Q' Y Y' : QuotientObject G Z} {A : RegularAction P H} {R R' I : FppfTorsor H}
  (B : FrameTranslation A R Q Y) (B' : FrameTranslation A R' Q' Y')
  (i : P ⟶ Q) (D : FrameModel A Y) (D' : FrameModel A Y')

private theorem exists_framing :
    ∃! u : R ⟶ D.R, ∀ {T : Over S} (r : T ⟶ R.X) (p : T ⟶ P.P.X),
      D.eval (r ≫ u.iso.hom) p = B.rep r (p ≫ i.e.iso.hom) := by
  apply D.existsUnique_hom R (fun r p => B.rep r (p ≫ i.e.iso.hom))
  · intro T V f r p
    rw [B.naturality, Category.assoc]
  · intro T r p
    rw [B.field, Category.assoc, i.comm]
  · intro T g r p
    rw [i.e.equivariant, B.equivariant]
  · intro T h r p
    obtain ⟨g, e, _⟩ := P.P.simplyTransitive p (A.action.act h p)
    rw [← e, i.e.equivariant]
    exact B.invariant h g r p _ (by rw [Category.assoc, i.comm]) e

/-- The translating torsor identifies with the torsor of frames of the
translated pair once the initial pair has a frame. -/
def framing : R ⟶ D.R := (B.exists_framing i D).exists.choose

lemma eval_framing {T : Over S} (r : T ⟶ R.X) (p : T ⟶ P.P.X) :
    D.eval (r ≫ (B.framing i D).iso.hom) p = B.rep r (p ≫ i.e.iso.hom) :=
  (B.exists_framing i D).exists.choose_spec r p

variable (u : R ⟶ R') (w : Q ⟶ Q') (v : Y ⟶ Y')
  (h : ∀ {T : Over S} (r : T ⟶ R.X) (q : T ⟶ Q.P.X),
    B.rep r q ≫ v.e.iso.hom = B'.rep (r ≫ u.iso.hom) (q ≫ w.e.iso.hom))

include h in
lemma framing_naturality : B.framing i D ≫ D.map D' v = u ≫ B'.framing (i ≫ w) D' := by
  apply Hom.ext
  apply Iso.ext
  apply D'.ext
  intro T r p
  change D'.eval (r ≫ (B.framing i D).iso.hom ≫ (D.map D' v).iso.hom) p =
    D'.eval (r ≫ u.iso.hom ≫ (B'.framing (i ≫ w) D').iso.hom) p
  rw [← Category.assoc, ← Category.assoc, D.eval_map, B.eval_framing, B'.eval_framing, h, Category.assoc]
  rfl

variable (E : FrameModel A P) [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
  (s : 𝟙_ (Over S) ⟶ I.X)

/-- The identity frame and the given section fix the normalization of frames. -/
def origin : E.R ≅ I :=
  (asIso (show trivial H ⟶ E.R from E.R.ofSection E.identityFrame)).symm ≪≫
    asIso (show trivial H ⟶ I from I.ofSection s)

/-- The frame of a translated pair corresponding to a trivialization of the
translating torsor. Both arrows start at the reference. -/
def framedEquiv : (I ⟶ R) ≃ (P ⟶ Y) :=
  (Iso.homCongr (origin E s).symm (asIso (B.framing i D))).trans
    (Equiv.ofBijective (E.map D) ⟨E.map_injective D, E.map_surjective D⟩).symm

lemma map_framedEquiv (g : I ⟶ R) :
    E.map D (B.framedEquiv i D E s g) = (origin E s).hom ≫ g ≫ B.framing i D :=
  (Equiv.ofBijective (E.map D) ⟨E.map_injective D, E.map_surjective D⟩).apply_symm_apply _

include h in
lemma framedEquiv_naturality (g : I ⟶ R) :
    B.framedEquiv i D E s g ≫ v = B'.framedEquiv (i ≫ w) D' E s (g ≫ u) := by
  apply E.map_injective D'
  rw [E.map_comp D, map_framedEquiv, map_framedEquiv, Category.assoc, Category.assoc,
    B.framing_naturality B' i D D' u w v h, Category.assoc]

lemma origin_point : E.identityFrame ≫ (origin E s).hom.iso.hom = s := by
  let f : trivial H ⟶ E.R := E.R.ofSection E.identityFrame
  let g : trivial H ⟶ I := I.ofSection s
  have a : f ≫ (origin E s).hom = g := by
    change f ≫ inv f ≫ g = g
    rw [IsIso.hom_inv_id_assoc]
  have b := congrArg I.sectionOfHom a
  have d : E.R.sectionOfHom f = E.identityFrame := E.R.trivializationEquiv.apply_symm_apply _
  rw [← d]
  unfold sectionOfHom
  rw [Category.assoc]
  exact b.trans (I.trivializationEquiv.apply_symm_apply _)

/-- On points the induced frame is given by the original frame and the
section of the translating torsor, followed by the twist quotient. -/
lemma framedEquiv_apply (g : I ⟶ R) {T : Over S} (p : T ⟶ P.P.X) :
    p ≫ (B.framedEquiv i D E s g).e.iso.hom =
      B.rep (toUnit T ≫ s ≫ g.iso.hom) (p ≫ i.e.iso.hom) := by
  have a : E.eval (toUnit T ≫ E.identityFrame) p = p := by
    rw [E.eval_comp, FrameModel.identityFrame, Equiv.apply_symm_apply]
  have b := E.eval_map D (B.framedEquiv i D E s g) (toUnit T ≫ E.identityFrame) p
  rw [a, B.map_framedEquiv] at b
  refine b.symm.trans ?_
  change D.eval ((toUnit T ≫ E.identityFrame) ≫ (origin E s).hom.iso.hom ≫
    g.iso.hom ≫ (B.framing i D).iso.hom) p = _
  rw [← Category.assoc, Category.assoc (toUnit T), origin_point, ← Category.assoc,
    Category.assoc (toUnit T) s, B.eval_framing]

end Langlands.Ngo.Hitchin.DiscProduct.FrameTranslation

namespace Langlands.Ngo.Hitchin

/-- Translation acts on frames. For each frame of a pair, the induced map
from trivializations of the translating torsor is bijective. -/
structure DiscProduct.FramedAction {Y Z T U : Type (u+1)} [Category.{u} Y] [Category.{u} Z]
    [Category.{u} T] [Category.{u} U] (j : Y ⥤ Z) (r : T ⥤ U) (A : Z) (P : U)
    (t : Y × T ⥤ T) where
  identify : ∀ (R : Y) (Q : T), (P ⟶ r.obj Q) → ((A ⟶ j.obj R) ≃ (P ⟶ r.obj (t.obj (R, Q))))
  natural : ∀ {R R' : Y} {Q Q' : T} (u : R ⟶ R') (w : Q ⟶ Q') (i : P ⟶ r.obj Q)
    (g : A ⟶ j.obj R), identify R Q i g ≫ r.map (t.map (CategoryTheory.Prod.mkHom u w)) =
      identify R' Q' (i ≫ r.map w) (g ≫ j.map u)

namespace HiggsFiber

open DiscProduct TwistBaseChange
open scoped HiggsPair

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

variable {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
  {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
  {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
  (E : StabilizerEvaluation (G := G) b χ J.toGrp) (P : HiggsFiber X a χ h)
  {U : Scheme.{u}} (i : U ⟶ (family X S).left) (reg : P.RegularOver E i)
  [IsAffineHom G.X.hom] [IsAffineHom J.X.hom]

attribute [local instance] TwistBaseChange.action

local notation "rᵢ" => restrictFixed i a h
local notation "jᵢ" => FppfTorsor.pullbackFunctor (CommGroupScheme.toGrp (centralizer X J a)) i
local notation "Hᵢ" => Functor.obj (baseChange i) (CommGroupScheme.toGrp (centralizer X J a))

lemma restrictedTranslation_map {R R' : Picard X J a} {Q Q' : HiggsFiber X a χ h}
    (u : R ⟶ R') (w : Q ⟶ Q') {T : Over U} (r : T ⟶ (R.pullback i).X)
    (q : T ⟶ ((rᵢ).obj Q).P.X) :
    (P.restrictedTranslation E Q i reg R).rep r q ≫ ((rᵢ).map (twistMap E u w)).e.iso.hom =
    (P.restrictedTranslation E Q' i reg R').rep (r ≫ ((jᵢ).map u).iso.hom)
      (q ≫ ((rᵢ).map w).e.iso.hom) := by
  apply (point i (Q'.twist E R').pair.bundle.X T).injective
  change point i _ T ((lift r q ≫ binary i (Q.twistQuotient E R)) ≫
      (Over.pullback i).map (onBundle (twistMap E u w))) =
    point i _ T (lift (r ≫ (Over.pullback i).map u.iso.hom) (q ≫ (Over.pullback i).map (onBundle w)) ≫
      binary i (Q'.twistQuotient E R'))
  rw [point_map, point_binary, point_binary, point_map, point_map]
  exact rep_twistMap E u w (point i R.X T r) (point i Q.pair.bundle.X T q)

/-- The actual Picard action acts on open frames in both variables. -/
def restrictedFrames
    [IsAffineHom (Hᵢ).X.hom] [Flat (Hᵢ).X.hom] [LocallyOfFinitePresentation (Hᵢ).X.hom]
    (rel : ∀ Q, LocallyRelated ((rᵢ).obj P) Q) {I : Picard X J a}
    (s : 𝟙_ (Over U) ⟶ (I.pullback i).X) :
    FramedAction jᵢ rᵢ ((jᵢ).obj I) ((rᵢ).obj P) (picardAction E a h) := by
  let M := (P.regularAction E i reg).models rel
  exact {
    identify := fun R Q l => (P.restrictedTranslation E Q i reg R).framedEquiv l (M _) (M _) s
    natural := fun {R R' Q Q'} u w l g =>
      (P.restrictedTranslation E Q i reg R).framedEquiv_naturality
        (P.restrictedTranslation E Q' i reg R') l (M _) (M _) _ _ _
        (P.restrictedTranslation_map E i reg u w) (M _) s g }

end HiggsFiber
end Langlands.Ngo.Hitchin
