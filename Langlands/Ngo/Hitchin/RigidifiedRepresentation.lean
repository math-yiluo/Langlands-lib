import Langlands.Ngo.Hitchin.FramedReindex
import Langlands.Ngo.Hitchin.LineTwistChart

/-! # The relative rigidified Picard functor of a family of parameters -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Hitchin

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {B : Scheme.{u}} (X : Over B) {A : Over B} {C : Over X.left}
  (J : CommGroupScheme C.left) (a : Parameter X C A) (x : A ⟶ X)
  {T T' T'' : Over A.left}

/-- Universal parameter restricted to a test scheme over its parameter space. -/
abbrev testParameter (T : Over A.left) : Parameter X C ((Over.map A.hom).obj T) :=
  (Over.pullback X.hom).map (testProjection A T) ≫ a

/-- The family of curves over a test, viewed over the coefficient scheme. -/
def parameterTests : Over A.left ⥤ Over C.left where
  obj T := Over.mk (testParameter X a T).left
  map {T' T} f := Over.homMk ((Over.pullback X.hom).map ((Over.map A.hom).map f)).left (by
    change _ ≫ (testParameter X a T).left = (testParameter X a T').left
    rw [← Over.comp_left]
    unfold testParameter
    rw [← Category.assoc, ← Functor.map_comp, testProjection_natural])
  map_id _ := by ext1; simp
  map_comp _ _ := by ext1; simp

/-- The square of marked points commutes under a change of test scheme. -/
theorem testMark_natural (f : T' ⟶ T) :
    f.left ≫ (markedTest X (testProjection A T ≫ x)).hom =
      (markedTest X (testProjection A T' ≫ x)).hom ≫ ((parameterTests X a).map f).left := by
  change f.left ≫ (𝟙 _ ≫ mark X (testProjection A T ≫ x)) =
    (𝟙 _ ≫ mark X (testProjection A T' ≫ x)) ≫
      ((Over.pullback X.hom).map ((Over.map A.hom).map f)).left
  apply Limits.pullback.hom_ext
  · simp [mark]
  · simp [mark, testProjection]

/-- The framed groupoid evaluated on a test over the parameter space. -/
abbrev rigidifiedFiber (T : Over A.left) :=
  FramedTorsor.Fiber J.toGrp ((parameterTests X a).obj T)
    (markedTest X (testProjection A T ≫ x))

/-- Pullback in the family of framed groupoids. -/
def rigidifiedRestrict (f : T' ⟶ T) :
    rigidifiedFiber X J a x T ⥤ rigidifiedFiber X J a x T' :=
  FramedTorsor.restrict J.toGrp ((parameterTests X a).map f) f.left
    (testMark_natural X a x f)

section
open FramedTorsor
variable {Y : Scheme.{u}} (G : GroupScheme Y) {U V W : Over Y}
  {M : Over U.left} {N : Over V.left} {L : Over W.left}

private theorem restrictIdOfEq (f : U ⟶ U) (hf : f = 𝟙 U)
    (hi : 𝟙 M.left ≫ M.hom = M.hom ≫ f.left) (P : Fiber G U M) :
    IsIsomorphic (restrictObj G f (𝟙 M.left) hi P) P := by
  subst f
  exact Groupoid.isIsomorphic_iff_nonempty_hom.mpr ⟨restrictId G P⟩

private theorem restrictCompOfEq (f : U ⟶ V) (g : V ⟶ W) (d : U ⟶ W) (hd : d = f ≫ g)
    (i : M.left ⟶ N.left) (j : N.left ⟶ L.left)
    (hi : i ≫ N.hom = M.hom ≫ f.left) (hj : j ≫ L.hom = N.hom ≫ g.left)
    (hij : (i ≫ j) ≫ L.hom = M.hom ≫ d.left) (P : Fiber G W L) :
    IsIsomorphic (restrictObj G f i hi (restrictObj G g j hj P))
      (restrictObj G d (i ≫ j) hij P) := by
  subst d
  exact Groupoid.isIsomorphic_iff_nonempty_hom.mpr ⟨restrictComp G f i hi g j hj P⟩

end

theorem rigidifiedRestrict_id (P : rigidifiedFiber X J a x T) :
    IsIsomorphic ((rigidifiedRestrict X J a x (𝟙 T)).obj P) P :=
  restrictIdOfEq J.toGrp (U := (parameterTests X a).obj T)
    (M := markedTest X (testProjection A T ≫ x)) _
    ((parameterTests X a).map_id T) (testMark_natural X a x (𝟙 T)) P

theorem rigidifiedRestrict_comp (f : T'' ⟶ T') (g : T' ⟶ T)
    (P : rigidifiedFiber X J a x T) :
    IsIsomorphic ((rigidifiedRestrict X J a x f).obj ((rigidifiedRestrict X J a x g).obj P))
      ((rigidifiedRestrict X J a x (f ≫ g)).obj P) :=
  restrictCompOfEq J.toGrp (U := (parameterTests X a).obj T'')
    (V := (parameterTests X a).obj T') (W := (parameterTests X a).obj T)
    (M := markedTest X (testProjection A T'' ≫ x))
    (N := markedTest X (testProjection A T' ≫ x)) (L := markedTest X (testProjection A T ≫ x))
    _ _ _ ((parameterTests X a).map_comp f g) f.left g.left
    (testMark_natural X a x f) (testMark_natural X a x g) (testMark_natural X a x (f ≫ g)) P

/-- Isomorphism classes of torsors with trivialization at the mark. -/
def rigidifiedClasses : Presheaf A.left where
  obj T := Quotient (isIsomorphicSetoid (rigidifiedFiber X J a x T.unop))
  map f := ↾(Quotient.map (rigidifiedRestrict X J a x f.unop).obj
    (fun _ _ ⟨i⟩ => ⟨(rigidifiedRestrict X J a x f.unop).mapIso i⟩))
  map_id T := by
    apply ConcreteCategory.hom_ext
    intro q
    refine Quotient.inductionOn q fun P => ?_
    exact Quotient.sound (rigidifiedRestrict_id X J a x P)
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro q
    refine Quotient.inductionOn q fun P => ?_
    exact (Quotient.sound (rigidifiedRestrict_comp X J a x g.unop f.unop P)).symm

/-- The point assigned to a framed torsor by a representation. -/
def rigidifiedValue {P : CommGroupScheme A.left}
    (e : rigidifiedClasses X J a x ≅ (schemeYoneda A.left).obj P.X)
    (R : rigidifiedFiber X J a x T) : T ⟶ P.X :=
  (e.hom.app (op T) (Quotient.mk _ R)).down

/-- Smooth group scheme presentation of the rigidified Picard functor.
Thinness ensures that the isomorphism classes retain all the groupoid information. -/
structure RigidifiedRepresentation where
  group : CommGroupScheme A.left
  smooth : Smooth group.X.hom
  represents : rigidifiedClasses X J a x ≅ (schemeYoneda A.left).obj group.X
  thin : ∀ (T : Over A.left) (R S : rigidifiedFiber X J a x T), Subsingleton (R ⟶ S)
  product : ∀ (T : Over A.left) (R S : rigidifiedFiber X J a x T),
    ∃ D : FppfTorsor.ContractedProduct R.torsor S.torsor,
      rigidifiedValue X J a x (P := group) represents (R.product S D) =
        rigidifiedValue X J a x (P := group) represents R *
        rigidifiedValue X J a x (P := group) represents S

namespace RigidifiedRepresentation
variable {X J a x} (E : RigidifiedRepresentation X J a x)

attribute [instance] smooth

/-- Classification on objects of the framed groupoid. -/
def point (R : rigidifiedFiber X J a x T) : T ⟶ E.group.X :=
  rigidifiedValue X J a x (P := E.group) E.represents R

theorem point_natural (f : T' ⟶ T) (R : rigidifiedFiber X J a x T) :
    E.point ((rigidifiedRestrict X J a x f).obj R) = f ≫ E.point R :=
  congrArg (fun z : ULift.{u + 1} (T' ⟶ E.group.X) => z.down)
    (types_congr_hom (E.represents.hom.naturality f.op) (Quotient.mk _ R))

theorem point_eq_iff (R S : rigidifiedFiber X J a x T) :
    E.point R = E.point S ↔ IsIsomorphic R S := by
  change ((E.represents.app (op T)).toEquiv.trans Equiv.ulift) (Quotient.mk _ R) =
    ((E.represents.app (op T)).toEquiv.trans Equiv.ulift) (Quotient.mk _ S) ↔ _
  rw [Equiv.apply_eq_iff_eq]
  exact ⟨Quotient.exact, fun h => Quotient.sound h⟩

theorem point_surjective (T : Over A.left) : Function.Surjective (E.point (T := T)) := by
  intro p
  obtain ⟨q, hq⟩ := ((E.represents.app (op T)).toEquiv.trans Equiv.ulift).surjective p
  obtain ⟨R, rfl⟩ := Quotient.exists_rep q
  exact ⟨R, hq⟩

/-- A universal framed torsor on the curve family over the representing scheme. -/
def universal : rigidifiedFiber X J a x E.group.X :=
  (E.point_surjective E.group.X (𝟙 _)).choose

@[simp] theorem point_universal : E.point E.universal = 𝟙 _ :=
  (E.point_surjective E.group.X (𝟙 _)).choose_spec

/-- At its classifying point a framed torsor is uniquely isomorphic to the
restriction of the universal one. -/
theorem universal_property (R : rigidifiedFiber X J a x T) :
    Nonempty (Unique ((rigidifiedRestrict X J a x (E.point R)).obj E.universal ⟶ R)) := by
  have h : IsIsomorphic ((rigidifiedRestrict X J a x (E.point R)).obj E.universal) R :=
    (E.point_eq_iff _ _).mp (by rw [point_natural, point_universal, Category.comp_id])
  obtain ⟨i⟩ := Groupoid.isIsomorphic_iff_nonempty_hom.mp h
  exact ⟨⟨⟨i⟩, fun j => (E.thin T _ R).elim j i⟩⟩

theorem point_product (R S : rigidifiedFiber X J a x T)
    (D : FppfTorsor.ContractedProduct R.torsor S.torsor) :
    E.point (R.product S D) = E.point R * E.point S := by
  obtain ⟨D', h⟩ := E.product T R S
  apply Eq.trans _ h
  apply (E.point_eq_iff _ _).mpr
  exact Groupoid.isIsomorphic_iff_nonempty_hom.mpr
    ⟨R.productMap S D D' (𝟙 R) (𝟙 S)⟩

end RigidifiedRepresentation
end Langlands.Ngo.Hitchin
