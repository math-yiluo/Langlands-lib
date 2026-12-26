import Langlands.Ngo.Hitchin.FramingForget

/-! # Marked group points as frames on the trivial bundle -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace Langlands.Ngo.Hitchin.Framing

variable {k Ω : Type u} [Field k] [Field Ω] (X : Over (Spec (.of k))) {C : Over X.left}
  (J₀ : CommGroupScheme C.left) {t : Spec (.of Ω) ⟶ Spec (.of k)}
  (p : Parameter X C (Over.mk t)) (x : Over.mk t ⟶ X)
  {T V : Over (Spec (.of Ω))}

abbrev testMark (T : Over (Spec (.of Ω))) := markedTest X (testProjection (Over.mk t) T ≫ x)

@[reassoc] theorem testMark_curve (T : Over (Spec (.of Ω))) :
    (testMark X x T).hom ≫ (testCurveMap X p T).left = T.hom ≫ mark X x := by
  change (𝟙 _ ≫ mark X (testProjection (Over.mk t) T ≫ x)) ≫
    ((Over.pullback X.hom).map (testProjection (Over.mk t) T)).left = _
  apply Limits.pullback.hom_ext <;> simp [mark, testProjection]

private def testMarkIso (T : Over (Spec (.of Ω))) :
    (Over.map (testParameter X p T).left).obj (testMark X x T) ≅
      (Over.map p.left).obj ((Over.map (mark X x)).obj T) :=
  Over.isoMk (Iso.refl _) (by
    change 𝟙 _ ≫ (T.hom ≫ mark X x) ≫ p.left =
      (testMark X x T).hom ≫ (testCurveMap X p T).left ≫ p.left
    rw [Category.id_comp, testMark_curve_assoc, Category.assoc])

private def precomp {S : Scheme.{u}} (G : GroupScheme S) {A B : Over S} (e : A ≅ B) :
    (B ⟶ G.X) ≃* (A ⟶ G.X) where
  toFun g := e.hom ≫ g
  invFun g := e.inv ≫ g
  left_inv g := e.inv_hom_id_assoc g
  right_inv g := e.hom_inv_id_assoc g
  map_mul' := MonObj.comp_mul _

/-- The multiplicative identification of points of the marked group with
frames on the trivial bundle over the test curve. -/
def frameEquiv (T : Over (Spec (.of Ω))) :
    (T ⟶ (markedGroup X J₀ p x).X) ≃*
      (testMark X x T ⟶ (testCentralizer X J₀ p T).X) :=
  (baseChangePointsEquiv (mark X x) (centralizer X J₀ p).toGrp T).trans
    ((baseChangePointsEquiv p.left J₀.toGrp _).trans
      ((precomp J₀.toGrp (testMarkIso X p x T)).trans
        (baseChangePointsEquiv (testParameter X p T).left J₀.toGrp (testMark X x T)).symm))

@[reassoc] theorem frameEquiv_fst (g : T ⟶ (markedGroup X J₀ p x).X) :
    (frameEquiv X J₀ p x T g).left ≫ Limits.pullback.fst J₀.X.hom (testParameter X p T).left =
      g.left ≫ Limits.pullback.fst (centralizer X J₀ p).X.hom (mark X x) ≫
        Limits.pullback.fst J₀.X.hom p.left := by
  let e := baseChangePointsEquiv (testParameter X p T).left J₀.toGrp (testMark X x T)
  let a := (baseChangePointsEquiv (mark X x) (centralizer X J₀ p).toGrp T) g
  let b := (baseChangePointsEquiv p.left J₀.toGrp _) a
  have h : e (frameEquiv X J₀ p x T g) = (testMarkIso X p x T).hom ≫ b :=
    e.apply_symm_apply _
  have h' := congrArg Over.Hom.left h
  change (frameEquiv X J₀ p x T g).left ≫ Limits.pullback.fst J₀.X.hom (testParameter X p T).left =
    𝟙 _ ≫ (g.left ≫ Limits.pullback.fst (centralizer X J₀ p).X.hom (mark X x)) ≫
      Limits.pullback.fst J₀.X.hom p.left at h'
  rwa [Category.id_comp, Category.assoc] at h'

section
variable {S U : Scheme.{u}} (H : GroupScheme S) (K : GroupScheme U)
  [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
  [Flat K.X.hom] [LocallyOfFinitePresentation K.X.hom]

/-- The regular action is preserved by pullback and transport of the group. -/
def trivialPull (b : U ⟶ S) (e : (baseChange b).obj H ≅ K) :
    (((trivial H).pullback b).changeGroup e).Hom (trivial K) where
  iso := (Grp.forget (Over U)).mapIso e
  equivariant {Z} g y := by
    rw [changeGroup_smul]
    let z : Z ⟶ ((baseChange b).obj H).X := y
    change ((g ≫ e.inv.hom.hom) * z) ≫ e.hom.hom.hom = g * (z ≫ e.hom.hom.hom)
    rw [MonObj.mul_comp, Category.assoc]
    change (g ≫ (e.inv ≫ e.hom).hom.hom) * _ = _
    rw [e.inv_hom_id]
    exact congrArg (fun a => a * (z ≫ e.hom.hom.hom)) (Category.comp_id g)

end

variable [Smooth J₀.X.hom]

theorem testSmooth (T : Over (Spec (.of Ω))) :
    Smooth (testCentralizer X J₀ p T).X.hom := centralizer_smooth X J₀ _

attribute [local instance] testSmooth

def framedUnit (g : T ⟶ (markedGroup X J₀ p x).X) : rigidifiedFiber X J₀ p x T :=
  ⟨trivial (testCentralizer X J₀ p T).toGrp, frameEquiv X J₀ p x T g⟩

theorem framedUnit_restrict (f : V ⟶ T) (g : T ⟶ (markedGroup X J₀ p x).X) :
    IsIsomorphic ((rigidifiedRestrict X J₀ p x f).obj (framedUnit X J₀ p x g))
      (framedUnit X J₀ p x (f ≫ g)) := by
  let b := (parameterTests X p).map f
  let F := framedUnit X J₀ p x g
  let r := (rigidifiedRestrict X J₀ p x f).obj F
  let a := trivialPull (testCentralizer X J₀ p T).toGrp (testCentralizer X J₀ p V).toGrp
    b.left (groupComparison J₀.toGrp b)
  refine Groupoid.isIsomorphic_iff_nonempty_hom.mpr ⟨⟨a, ?_⟩⟩
  change r.frame ≫ (groupComparison J₀.toGrp b).hom.hom.hom = frameEquiv X J₀ p x V (f ≫ g)
  apply Over.OverMorphism.ext
  apply Limits.pullback.hom_ext
  · have h := FramedTorsor.restrictObj_projection J₀.toGrp (A := testMark X x V)
      (B := testMark X x T) b f.left (testMark_natural X p x f) F
    change r.frame.left ≫ Limits.pullback.fst (testCentralizer X J₀ p T).X.hom b.left =
      f.left ≫ (frameEquiv X J₀ p x T g).left at h
    rw [Over.comp_left, Category.assoc]
    refine (congrArg (r.frame.left ≫ ·) (Descent.pullbackComparison_hom_fst
      _ _ _ (Over.w b) J₀.toGrp)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ Limits.pullback.fst J₀.X.hom (testParameter X p T).left) h).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (f.left ≫ ·) (frameEquiv_fst X J₀ p x g)).trans ?_
    exact (Category.assoc _ _ _).symm.trans (frameEquiv_fst X J₀ p x (f ≫ g)).symm
  · exact (Over.w _).trans (Over.w _).symm

end Langlands.Ngo.Hitchin.Framing
