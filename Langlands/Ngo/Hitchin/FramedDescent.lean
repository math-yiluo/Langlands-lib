import Langlands.Ngo.Hitchin.FramedDescentLifts
import Langlands.Ngo.Hitchin.RigidifiedEvaluation

/-! # Fppf descent of rigidified Picard classes -/

noncomputable section
universe u t

open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor.ArrowDescent

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000

namespace MarkedTests
variable {B S : Scheme.{u}} {T : Over B} {ι : Type t} {X : ι → Over B} {f : ∀ i, X i ⟶ T}
  (hf : Sieve.ofArrows _ f ∈ Scheme.fppfTopology.over B T)

include hf in
private lemma schemeSheaf (Z : Scheme.{u}) :
    Presieve.IsSheafFor ((Over.forget B).op ⋙ yoneda.obj Z) (Presieve.ofArrows _ f) := by
  have h := (Over.forget B).op_comp_isSheaf_of_types (Scheme.fppfTopology.over B)
    Scheme.fppfTopology (Scheme.fppfTopology.yoneda.obj Z)
  exact h.isSheafFor _ hf

include hf in
private lemma schemeExt {Z : Scheme.{u}} {a b : T.left ⟶ Z}
    (h : ∀ i, (f i).left ≫ a = (f i).left ≫ b) : a = b := by
  apply (schemeSheaf hf Z).isSeparatedFor.ext (t₁ := a) (t₂ := b)
  rintro _ _ ⟨i⟩
  exact h i

variable (D : MarkedTests B S)

include hf in
/-- For a framed source, projection tests whether a given underlying
arrow is frame-preserving locally on the target. -/
lemma preserves_of_cover (P Q : D.Framed T) (e : D.forget P ⟶ D.forget Q)
    (h : ∀ i, D.Preserves (D.restrict (f i) P) (D.restrict (f i) Q)
      ((D.F.map (f i).op.toLoc).toFunctor.map e)) : D.Preserves P Q e := by
  apply Over.OverMorphism.ext
  change P.frame.left ≫ und e = Q.frame.left
  apply schemeExt hf
  intro i
  rw [← D.localFrame_map (f i) P Q e, ← D.localFrame_restrict (f i) Q]
  have w := D.localFrame_comp (f i) (D.forget Q) (h i) (𝟙 _)
  rw [Category.comp_id] at w
  exact w

variable [D.F.IsStack (Scheme.fppfTopology.over B)]

include hf in
/-- Local existence of framed arrows gives a global framed arrow. -/
theorem separated (ht : D.Thin) (P Q : D.Framed T)
    (h : ∀ i, Nonempty (D.restrict (f i) P ⟶ D.restrict (f i) Q)) : Nonempty (P ⟶ Q) := by
  let := D.F.isEquivalence_toDescentData f hf
  obtain ⟨e, he⟩ := D.exists_map f ht P Q h
  exact ⟨⟨lower e, D.preserves_of_cover hf P Q e he⟩⟩

namespace Matching
variable {D : MarkedTests B S} (M : D.Matching f)

include hf in
/-- Given descent of the underlying torsor, glue the projected frames as
scheme maps and check the equation of the mark locally. -/
lemma glueFrame (ht : D.Thin) (Z : D.Under T)
    (e : M.data ht ⟶ (D.F.toDescentData f).obj Z) :
    ∃ p : Over.mk (D.m T) ⟶ (tor Z).X, ∀ i,
      (f i).left ≫ p.left = D.localFrame (f i) (M.obj i) Z (M.component ht Z e i) := by
  let s i := D.localFrame (f i) (M.obj i) Z (M.component ht Z e i)
  obtain ⟨p, hp, _⟩ := (Presieve.isSheafFor_arrows_iff _ _).mp
    (schemeSheaf hf (tor Z).X.left) s (fun i j _ b c w => M.compatible ht Z e b c w)
  change T.left ⟶ (tor Z).X.left at p
  change ∀ i, (f i).left ≫ p = s i at hp
  have w : p ≫ (tor Z).X.hom = D.m T := by
    apply schemeExt hf
    intro i
    rw [← Category.assoc, hp]
    exact D.localFrame_over _ _ _ _
  exact ⟨Over.homMk p w, hp⟩

include hf in
/-- Effective descent up to framed isomorphism for any matching family. -/
theorem effective [D.F.IsStack (Scheme.fppfTopology.over B)] (ht : D.Thin) :
    ∃ Q : D.Framed T, ∀ i, Nonempty (M.obj i ⟶ D.restrict (f i) Q) := by
  let := D.F.isEquivalence_toDescentData f hf
  let Z := (D.F.toDescentData f).objPreimage (M.data ht)
  let e : M.data ht ⟶ (D.F.toDescentData f).obj Z :=
    ((D.F.toDescentData f).objObjPreimageIso (M.data ht)).inv
  obtain ⟨p, hp⟩ := M.glueFrame hf ht Z e
  let Q : D.Framed T := ⟨tor Z, p⟩
  refine ⟨Q, fun i => ?_⟩
  let d := M.component ht Z e i
  have w := D.preserves_of_localFrame (f i) (M.obj i) Q d (hp i).symm
  exact ⟨⟨lower d, w⟩⟩

end Matching
end MarkedTests

variable {B : Scheme.{u}} (X : Over B) {A : Over B} {C : Over X.left}
  (J : CommGroupScheme C.left) (a : Parameter X C A) (x : A ⟶ X)

/-- The curve tests of a parameter family with the compatible marked sections. -/
def markedParameterTests : MarkedTests A.left C.left where
  G := J.toGrp
  L := parameterTests X a
  m T := (markedTest X (testProjection A T ≫ x)).hom
  natural f := testMark_natural X a x f

variable [IsAffineHom J.X.hom] [Flat J.X.hom] [LocallyOfFinitePresentation J.X.hom]

/-- For an affine, flat, locally finitely presented group, injectivity of
marked evaluation on every test gives fppf descent of rigidified classes. -/
theorem rigidifiedClasses_isSheaf (he : ∀ T, Function.Injective (markedEvaluation X J a x T)) :
    Presheaf.IsSheaf (Scheme.fppfTopology.over A.left) (rigidifiedClasses X J a x) := by
  let D := markedParameterTests X J a x
  let : D.F.IsStack (Scheme.fppfTopology.over A.left) := parameterStack_isStack X J a
  have ht : D.Thin := fun T => (rigidified_thin_iff X J a x T).mpr (he T)
  rw [isSheaf_iff_isSheaf_of_type]
  intro T R hR
  let f := arrows T (Sieve.overEquiv T R)
  have hf : Sieve.ofArrows _ f ∈ Scheme.fppfTopology.over A.left T := by
    rwa [show Sieve.ofArrows _ f = R from sieve_eq R]
  rw [← sieve_eq R, Sieve.ofArrows, ← Presieve.isSheafFor_iff_generate,
    Presieve.isSheafFor_arrows_iff]
  intro q hq
  choose P hP using fun i => Quotient.exists_rep (q i)
  let M : D.Matching f := {
    obj := P
    related := by
      intro Y i j b c w
      have h := hq i j Y b c w
      rw [← hP i, ← hP j] at h
      apply Groupoid.isIsomorphic_iff_nonempty_hom.mp
      exact Quotient.exact h }
  obtain ⟨Q, hQ⟩ := M.effective hf ht
  refine ⟨Quotient.mk _ Q, fun i => ?_, ?_⟩
  · rw [← hP i]
    exact (Quotient.sound (Groupoid.isIsomorphic_iff_nonempty_hom.mpr (hQ i))).symm
  · intro q' hq'
    obtain ⟨P', rfl⟩ := Quotient.exists_rep q'
    apply Quotient.sound
    apply Groupoid.isIsomorphic_iff_nonempty_hom.mpr
    apply D.separated hf ht P' Q
    intro i
    have hi := hq' i
    rw [← hP i] at hi
    have hi' : IsIsomorphic (D.restrict (f i) P') (M.obj i) := Quotient.exact hi
    exact ⟨(Groupoid.isIsomorphic_iff_nonempty_hom.mp hi').some ≫ (hQ i).some⟩

end Langlands.Ngo.Hitchin
