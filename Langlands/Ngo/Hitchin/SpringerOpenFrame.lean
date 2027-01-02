import Langlands.Ngo.Hitchin.SpringerFraming
import Langlands.Ngo.Hitchin.RigidifiedTestTransport
import Langlands.Ngo.Hitchin.MarkingSections
import Langlands.Ngo.FamilyDiscChange

/-! # From open trivializations to a rigidification away from the discs -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

open FamilyDisc AffineTest

section Open
variable {Ω : Type u} [Field Ω] (Y : Over (Spec (.of Ω))) (J : CommGroupScheme Y.left)
  (s : Finset Y.left) (hs : ∀ y : s, IsClosed ({y.val} : Set Y.left))
  {V Z : CommAlgCat.{u} Ω}

/-- A bundle on the curve over an affine test, trivialized off the given fibres. -/
abbrev OpenFrame (V : CommAlgCat.{u} Ω) :=
  FramedTorsor.Fiber J.toGrp (family Y (spec V)) (FamilyDisc.away Y V s hs)

/-- Restrict the bundle and its open trivialization along a change of coefficients. -/
def openRestrict (h : V ⟶ Z) : OpenFrame Y J s hs V ⥤ OpenFrame Y J s hs Z :=
  FramedTorsor.restrict J.toGrp ((Over.pullback Y.hom).map ((algSpec (.of Ω)).map h.op))
    (awayMap Y h s hs).left (Over.w (awayMap Y h s hs))

/-- Open trivializations for the local classes, compatible up to isomorphism
with restriction and contracted product. -/
structure OpenFraming (P : CommAlgCat.{u} Ω ⥤ CommGrpCat.{u+1}) where
  value (V : CommAlgCat.{u} Ω) : P.obj V → OpenFrame Y J s hs V
  restrict {V Z : CommAlgCat.{u} Ω} (h : V ⟶ Z) (l : P.obj V) :
    Nonempty (value Z (P.map h l) ⟶ (openRestrict Y J s hs h).obj (value V l))
  multiply (V : CommAlgCat.{u} Ω) (l n : P.obj V) :
    ∃ K : FppfTorsor.ContractedProduct (value V l).torsor (value V n).torsor,
      Nonempty (value V (l * n) ⟶ (value V l).product (value V n) K)

end Open

namespace OpenFrame

section
variable {S : Scheme.{u}} {G : GroupScheme S} {R T : Over S}
  {A A' : Over R.left} {B B' : Over T.left}

/-- Precompose a framing with a map of its domain. -/
def along (j : A' ⟶ A) : FramedTorsor.Fiber G R A ⥤ FramedTorsor.Fiber G R A' where
  obj P := ⟨P.torsor, j ≫ P.frame⟩
  map f := ⟨f.torsorMap, by rw [Category.assoc, f.comm]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

private theorem along_restrict (f : R ⟶ T) (i : A.left ⟶ B.left)
    (hi : i ≫ B.hom = A.hom ≫ f.left) (i' : A'.left ⟶ B'.left)
    (hi' : i' ≫ B'.hom = A'.hom ≫ f.left) (j : A' ⟶ A) (l : B' ⟶ B)
    (h : j.left ≫ i = i' ≫ l.left) (P : FramedTorsor.Fiber G T B) :
    (along j).obj ((FramedTorsor.restrict G f i hi).obj P) =
      FramedTorsor.restrictObj G f i' hi' ((along l).obj P) := by
  apply congrArg (FramedTorsor.mk ((FppfTorsor.reindex G f).obj P.torsor))
  apply FramedTorsor.frame_ext G f (P := P.torsor)
  refine Eq.trans ?_ (FramedTorsor.restrictObj_projection G f i' hi' ((along l).obj P)).symm
  change (j ≫ (FramedTorsor.restrictObj G f i hi P).frame).left ≫ _ = i' ≫ (l ≫ P.frame).left
  rw [Over.comp_left, Category.assoc, FramedTorsor.restrictObj_projection,
    ← Category.assoc, h, Category.assoc, Over.comp_left]

end

variable {k Ω : Type u} [Field k] [Field Ω] (X : Over (Spec (.of k))) {C : Over X.left}
  (J : CommGroupScheme C.left) {t : Spec (.of Ω) ⟶ Spec (.of k)}
  (p : Parameter X C (Over.mk t)) (x : Over.mk t ⟶ X)
  (s : Finset (family X (Over.mk t)).left)
  (hs : ∀ y : s, IsClosed ({y.val} : Set (family X (Over.mk t)).left))
  (hx : ∀ z, mark X x z ∉ s) {V Z : CommAlgCat.{u} Ω}

local notation "Y" => Over.mk (projection X (Over.mk t))
local notation "Jₚ" => centralizer X J p
local notation "D" => markedParameterTests X J p x
local notation "L" => Over.pullback (projection X (Over.mk t))

/-- The two orders of forming the family agree over the coefficient scheme. -/
def curveComparison : parameterTests X p ≅ (L) ⋙ Over.map p.left :=
  NatIso.ofComponents (fun T => Over.isoMk
    ((Over.forget _).mapIso (Framing.curveIso X p T)) (by
      change (Framing.curveIso X p T).hom.left ≫ (family Y T).hom ≫ p.left = _
      rw [← Category.assoc, Over.w]
      rfl)) (by
    intro V T f
    apply Over.OverMorphism.ext
    change ((parameterTests X p).map f).left ≫ (Framing.curveIso X p T).hom.left =
      (Framing.curveIso X p V).hom.left ≫ ((L).map f).left
    apply Limits.pullback.hom_ext
    · have h (U : Over (Spec (.of Ω))) :
          (Framing.curveIso X p U).hom.left ≫ Limits.pullback.fst U.hom (Y).hom =
            projection X ((Over.map (Over.mk t).hom).obj U) :=
        (family_isPullback X (testProjection (Over.mk t) U)).flip.isoPullback_hom_fst
      have eq : ((L).map f).left ≫ Limits.pullback.fst T.hom (Y).hom =
          Limits.pullback.fst V.hom (Y).hom ≫ f.left := Limits.pullback.lift_fst _ _ _
      rw [Category.assoc, Category.assoc, eq, h, ← Category.assoc, h]
      exact (family_isPullback X ((Over.map (Over.mk t).hom).map f)).w
    · rw [Category.assoc, Category.assoc]
      change _ ≫ (Framing.curveIso X p T).hom.left ≫ (family Y T).hom =
        _ ≫ ((L).map f).left ≫ (family Y T).hom
      erw [Over.w (Framing.curveIso X p T).hom, Over.w ((L).map f),
        Over.w (Framing.curveIso X p V).hom]
      exact congrArg Over.Hom.left (testCurveMap_natural X p f))

local notation "F₀" => MarkedTests.factor D (Over.mk p.left) L (curveComparison X p)
local notation "U" => fun R => FamilyDisc.away Y R s hs

local instance (R : CommAlgCat.{u} Ω) : IsOpenImmersion (U R).hom :=
  inferInstanceAs (IsOpenImmersion ((family Y (spec R)).hom ⁻¹ᵁ (marks Y s hs).compl).ι)

lemma mark_eq (T : Over (Spec (.of Ω))) :
    (F₀).m T = (Framing.familyMark X x T).left :=
  Framing.testMark_family X p x T

include hx in
private theorem in_open (V : CommAlgCat.{u} Ω) :
    Set.range ((F₀).m (spec V)) ⊆ Set.range (U V).hom := by
  change _ ⊆ Set.range ((family Y (spec V)).hom ⁻¹ᵁ (marks Y s hs).compl).ι
  rw [mark_eq, Scheme.Opens.range_ι]
  rintro _ ⟨z, rfl⟩
  change (family Y (spec V)).hom ((Framing.familyMark X x (spec V)).left z) ∉ s
  rw [← Scheme.Hom.comp_apply, Over.w]
  exact hx ((spec V).hom z)

/-- The rigidifying section factors through the open complement. -/
def inclusion (V : CommAlgCat.{u} Ω) : Over.mk ((F₀).m (spec V)) ⟶ U V :=
  Over.homMk (IsOpenImmersion.lift _ _ (in_open X J p x s hs hx V))
    (IsOpenImmersion.lift_fac _ _ _)

local notation "m" => inclusion X J p x s hs hx

lemma inclusion_natural (h : V ⟶ Z) :
    (m Z).left ≫ (awayMap Y h s hs).left =
      ((algSpec (.of Ω)).map h.op).left ≫ (m V).left := by
  apply (cancel_mono (U V).hom).mp
  rw [Category.assoc, Category.assoc, Over.w, Over.w, Over.map_obj_hom, ← Category.assoc, Over.w]
  exact ((F₀).natural ((algSpec (.of Ω)).map h.op)).symm

/-- Evaluate the open trivialization on the marked section of the curve over `Ω`. -/
def evaluate (V : CommAlgCat.{u} Ω) : OpenFrame Y Jₚ s hs V ⥤ (F₀).Framed (spec V) :=
  along (G := (Jₚ).toGrp) (R := family Y (spec V)) (m V)

local notation "ev" => evaluate X J p x s hs hx

theorem evaluate_restrict (h : V ⟶ Z) (P : OpenFrame Y Jₚ s hs V) :
    (ev Z).obj ((openRestrict Y Jₚ s hs h).obj P) =
      (F₀).restrict ((algSpec (.of Ω)).map h.op) ((ev V).obj P) :=
  along_restrict (G := (Jₚ).toGrp) (R := family Y (spec Z)) (T := family Y (spec V))
    (A := U Z) (B := U V) (A' := Over.mk ((F₀).m (spec Z))) (B' := Over.mk ((F₀).m (spec V)))
    ((L).map ((algSpec (.of Ω)).map h.op))
    (awayMap Y h s hs).left (Over.w (awayMap Y h s hs)) ((algSpec (.of Ω)).map h.op).left
    ((F₀).natural ((algSpec (.of Ω)).map h.op)) (m Z) (m V)
    (inclusion_natural X J p x s hs hx h) P

theorem evaluate_product (P Q : OpenFrame Y Jₚ s hs V)
    (K : FppfTorsor.ContractedProduct P.torsor Q.torsor) :
    (ev V).obj (P.product Q K) = ((ev V).obj P).product ((ev V).obj Q) K := by
  apply congrArg (FramedTorsor.mk K.Q)
  exact comp_lift_assoc _ _ _ _

local notation "cmp" => MarkedTests.factorComparison D (Over.mk p.left) L (curveComparison X p)

/-- Restrict the open frame and express the result on the original parameter tests. -/
def rigidify (V : CommAlgCat.{u} Ω) : OpenFrame Y Jₚ s hs V ⥤ rigidifiedFiber X J p x (spec V) :=
  ev V ⋙ (cmp).functor (spec V)

local notation "rig" => rigidify X J p x s hs hx

theorem rigidify_restrict (h : V ⟶ Z) (P : OpenFrame Y Jₚ s hs V) :
    Nonempty ((rig Z).obj ((openRestrict Y Jₚ s hs h).obj P) ⟶
      (rigidifiedRestrict X J p x ((algSpec (.of Ω)).map h.op)).obj ((rig V).obj P)) := by
  unfold rigidify
  rw [Functor.comp_obj, evaluate_restrict]
  exact (cmp).compat ((algSpec (.of Ω)).map h.op) ((ev V).obj P)

theorem rigidify_product (P Q : OpenFrame Y Jₚ s hs V)
    (K : FppfTorsor.ContractedProduct P.torsor Q.torsor) :
    ∃ W : FppfTorsor.ContractedProduct ((rig V).obj P).torsor ((rig V).obj Q).torsor,
      (rig V).obj (P.product Q K) = ((rig V).obj P).product ((rig V).obj Q) W := by
  have h := (D).factor_multiplicative (Over.mk p.left) L (curveComparison X p)
  obtain ⟨W, hW⟩ := @h (spec V) ((CommGroupScheme.baseChange (family Y (spec V)).hom).obj Jₚ).comm
    ((testCentralizer X J p (spec V)).comm) ((ev V).obj P) ((ev V).obj Q) K
  refine ⟨W, ?_⟩
  unfold rigidify
  rw [Functor.comp_obj, evaluate_product]
  exact hW

/-- The input to the framed Picard homomorphism obtained from open trivializations. -/
def affineFraming {P : CommAlgCat.{u} Ω ⥤ CommGrpCat.{u+1}}
    (F : OpenFraming Y Jₚ s hs P) : AffineFraming P X J p x where
  value V l := (rig V).obj (F.value V l)
  restrict {V Z} h l := by
    obtain ⟨f⟩ := F.restrict h l
    obtain ⟨g⟩ := rigidify_restrict X J p x s hs hx h (F.value V l)
    exact Groupoid.isIsomorphic_iff_nonempty_hom.mpr ⟨(rig Z).map f ≫ g⟩
  multiply V l n := by
    obtain ⟨K, ⟨f⟩⟩ := F.multiply V l n
    obtain ⟨W, e⟩ := rigidify_product X J p x s hs hx (F.value V l) (F.value V n) K
    exact ⟨W, Groupoid.isIsomorphic_iff_nonempty_hom.mpr ⟨(rig V).map f ≫ eqToHom e⟩⟩

end OpenFrame
end Langlands.Ngo.Hitchin.DiscProduct
