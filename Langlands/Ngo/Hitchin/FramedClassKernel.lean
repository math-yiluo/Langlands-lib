import Langlands.Ngo.Hitchin.FramedClassProjection
import Langlands.Ngo.Hitchin.MarkingSections
import Langlands.Ngo.Hitchin.MarkedSectionFamily

/-! # Exactness of change of frame on the presheaf of classes -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 250000

namespace Langlands.Ngo.Hitchin.Framing

private lemma product_unit {S : Scheme.{u}} (H : GroupScheme S) [IsCommMonObj H.X] [Flat H.X.hom]
    [LocallyOfFinitePresentation H.X.hom] {W : Over S} (a b : W ⟶ H.X)
    (D : ContractedProduct (trivial H) (trivial H)) :
    (a * b) ≫ (D.unitHom (1 : 𝟙_ (Over S) ⟶ H.X)).iso.hom = lift a b ≫ D.q := by
  rw [D.comp_unitHom]
  change lift (toUnit W ≫ (1 : 𝟙_ (Over S) ⟶ H.X)) (a * b) ≫ D.q = _
  rw [MonObj.comp_one]
  exact (D.balanced a (1 : W ⟶ H.X) b).symm.trans
    (congrArg (fun c : W ⟶ H.X => lift c b ≫ D.q) (mul_one a))

private def trivialClassHom {S : Scheme.{u}} (H : GroupScheme S) [IsCommMonObj H.X]
    [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom] [IsAffineHom H.X.hom]
    (W : Over S) : (W ⟶ H.X) →* FramedTorsor.Classes H W := by
  let A := fun a : W ⟶ H.X => (⟨trivial H, a⟩ : FramedTorsor H W)
  refine MonoidHom.mk' (fun a => (A a).cls) ?_
  intro a b
  let D := (A a).contraction (A b)
  rw [← FramedTorsor.cls_product (A a) (A b) D]
  exact FramedTorsor.cls_eq ⟨D.unitHom (1 : 𝟙_ (Over S) ⟶ H.X), product_unit H a b D⟩

variable {k Ω : Type u} [Field k] [Field Ω] (X : Over (Spec (.of k))) {C : Over X.left}
  (J₀ : CommGroupScheme C.left) [Smooth J₀.X.hom] [IsAffineHom J₀.X.hom]
  {t : Spec (.of Ω) ⟶ Spec (.of k)} (p : Parameter X C (Over.mk t)) (x : Over.mk t ⟶ X)
  {T V : Over (Spec (.of Ω))}

attribute [local instance] testSmooth commTest affineTest flatTest lfpTest
local notation "Y" => Over.mk (projection X (Over.mk t))
local notation "J" => CommGroupScheme.toGrp (centralizer X J₀ p)
local notation "M" => markedGroup X J₀ p x
local notation "RF" => rigidifiedGroups X J₀ p x

/-- A point of the group at the mark specifies a frame on the trivial bundle. -/
def unitClassHom (T : Over (Spec (.of Ω))) : (T ⟶ (M).X) →* (RF).obj (op T) :=
  (trivialClassHom ((GroupScheme.baseChange (testParameter X p T).left).obj J₀.toGrp)
    (testMark X x T)).comp
    (frameEquiv X J₀ p x T).toMonoidHom

theorem unitClassHom_natural (b : V ⟶ T) (g : T ⟶ (M).X) :
    (RF).map b.op (unitClassHom X J₀ p x T g) = unitClassHom X J₀ p x V (b ≫ g) :=
  Quotient.sound (framedUnit_restrict X J₀ p x b g)

/-- The kernel on each test consists of values of sections of the group over the curve. -/
theorem unitClassHom_eq_one (g : T ⟶ (M).X) :
    unitClassHom X J₀ p x T g = 1 ↔ ∃ c : family Y T ⟶ (centralizer X J₀ p).X,
      familyMark X x T ≫ c = baseChangePointsEquiv (mark X x) J T g := by
  let H := (testCentralizer X J₀ p T).toGrp
  let Z := testMark X x T
  change (framedUnit X J₀ p x g).cls = (FramedTorsor.unit H Z).cls ↔ _
  rw [eq_comm, FramedTorsor.cls_eq_iff, FramedTorsor.unit_hom_iff]
  constructor
  · rintro ⟨s, hs⟩
    exact eval_section X J₀ p x g s hs
  rintro ⟨c, hc⟩
  let e := curveIso X p T
  let a := e.hom.left ≫ c.left ≫ Limits.pullback.fst J₀.X.hom p.left
  have ha : a ≫ J₀.X.hom = 𝟙 _ ≫ (testParameter X p T).left := by
    have h : c.left ≫ Limits.pullback.snd J₀.X.hom p.left = (family Y T).hom := Over.w c
    unfold a
    rw [Category.assoc, Category.assoc, Limits.pullback.condition, ← Category.assoc c.left, h,
      ← Category.assoc, Over.w e.hom, Category.id_comp]
    rfl
  let s : Over.mk (𝟙 ((parameterTests X p).obj T).left) ⟶ H.X :=
    Over.homMk (Limits.pullback.lift a (𝟙 _) ha) (Limits.pullback.lift_snd _ _ _)
  refine ⟨s, ?_⟩
  change toUnit Z ≫ s = frameEquiv X J₀ p x T g
  apply Over.OverMorphism.ext
  apply Limits.pullback.hom_ext
  · have hu : (toUnit Z).left = Z.hom := by
      rw [toUnit_unique (toUnit Z) (Over.homMk Z.hom)]
      rfl
    have hs : s.left ≫ Limits.pullback.fst J₀.X.hom (testParameter X p T).left = a :=
      Limits.pullback.lift_fst _ _ _
    change ((toUnit Z).left ≫ s.left) ≫ Limits.pullback.fst J₀.X.hom (testParameter X p T).left =
      (frameEquiv X J₀ p x T g).left ≫ Limits.pullback.fst J₀.X.hom (testParameter X p T).left
    rw [hu, Category.assoc, hs, frameEquiv_fst]
    change (testMark X x T).hom ≫ (curveIso X p T).hom.left ≫ c.left ≫ _ = _
    rw [← Category.assoc, testMark_family, ← Category.assoc, ← Over.comp_left, hc,
      baseChangePointsEquiv_left, Category.assoc]
  · exact (Over.w _).trans (Over.w _).symm

variable {X J₀ p}
variable (P : UnframedPicardRepresentation (Over.mk (projection X (Over.mk t)))
  (centralizer X J₀ p))

/-- The unframed point is independent of the frame on the trivial torsor. -/
theorem projectionHom_unitClass (g : T ⟶ (M).X) :
    projectionHom x P T (unitClassHom X J₀ p x T g) = 1 := by
  refine Eq.trans ?_ ((congrArg (projectionHom x P T)
    (unitClassHom X J₀ p x T).map_one).trans (projectionHom x P T).map_one)
  exact underlyingPoint_hom x P (F := framedUnit X J₀ p x g) (F' := framedUnit X J₀ p x 1) (𝟙 _)

private lemma unitClass_of_trivial (D : rigidifiedFiber X J₀ p x V)
    (a : trivial (testCentralizer X J₀ p V).toGrp ⟶ D.torsor) :
    ∃ g : V ⟶ (M).X, unitClassHom X J₀ p x V g = rigidifiedClass X J₀ p x D := by
  let g := (frameEquiv X J₀ p x V).symm (D.frame ≫ a.iso.inv)
  refine ⟨g, ?_⟩
  change (framedUnit X J₀ p x g).cls = D.cls
  apply FramedTorsor.cls_eq
  refine ⟨a, ?_⟩
  change frameEquiv X J₀ p x V g ≫ a.iso.hom = D.frame
  exact (congrArg (· ≫ a.iso.hom) ((frameEquiv X J₀ p x V).apply_symm_apply
    (D.frame ≫ a.iso.inv))).trans (by rw [Category.assoc, Iso.inv_hom_id, Category.comp_id])

private def trivial_onFramedTest (G' : Bun Y J V)
    (s : Over.mk (𝟙 (family Y V).left) ⟶ G'.X) :
    trivial (testCentralizer X J₀ p V).toGrp ⟶ (onFramedTest X J₀ p V).obj G' := by
  let e := (curveIso X p V).hom
  let Z := Over.mk (𝟙 ((parameterTests X p).obj V).left)
  let W := (onFramedTest X J₀ p V).obj G'
  let r : Z ⟶ W.X := (G'.pullbackPointsEquiv e.left Z).symm
    ((Over.homMk e.left (by simp [Z]) : (Over.map e.left).obj Z ⟶ Over.mk (𝟙 (family Y V).left)) ≫ s)
  exact W.ofSection r

private lemma unitClass_of_section (L : rigidifiedFiber X J₀ p x T) (G : Bun Y J T)
    (i : (onFramedTest X J₀ p T).obj G ⟶ L.torsor) (b : V ⟶ T)
    (s : Over.mk (𝟙 (family Y V).left) ⟶ ((Bun.restrict Y J b).obj G).X) :
    ∃ g : V ⟶ (M).X, unitClassHom X J₀ p x V g =
      rigidifiedClass X J₀ p x ((rigidifiedRestrict X J₀ p x b).obj L) := by
  apply unitClass_of_trivial
  exact trivial_onFramedTest ((Bun.restrict Y J b).obj G) s ≫ (restrictIso X J₀ p b G).inv ≫
    (reindex J₀.toGrp ((parameterTests X p).map b)).map i

private lemma cover_unitClass_aux (L : rigidifiedFiber X J₀ p x T)
    (h : underlyingPoint x P L = 1) (U : Sieve T)
    (hu : ∀ (V : Over (Spec (.of Ω))) (b : V ⟶ T) (g : V ⟶ (M).X),
      unitClassHom X J₀ p x V g = rigidifiedClass X J₀ p x
        ((rigidifiedRestrict X J₀ p x b).obj L) → U b) :
    U ∈ Scheme.fppfTopology.over _ T := by
  have := onFramedTest_equiv X J₀ p T
  let A := onFramedTest X J₀ p T
  let G := A.objPreimage L.torsor
  have hG : P.point G = 1 := h
  let := centralizer_smooth X J₀ p
  refine P.cover_of_trivial G hG U ?_
  intro V b s
  obtain ⟨g, hg⟩ := unitClass_of_section x L G (A.objObjPreimageIso L.torsor).hom b s
  exact hu V b g hg

/-- A class with trivial unframed image is fppf locally given by a change of frame. -/
theorem cover_unitClass (q : (RF).obj (op T)) (h : projectionHom x P T q = 1)
    (U : Sieve T) (hu : ∀ (V : Over (Spec (.of Ω))) (b : V ⟶ T) (g : V ⟶ (M).X),
      unitClassHom X J₀ p x V g = (RF).map b.op q → U b) :
    U ∈ Scheme.fppfTopology.over _ T := by
  revert h hu
  exact Quotient.inductionOn q fun L h hu => cover_unitClass_aux x P L h U hu

end Langlands.Ngo.Hitchin.Framing
