import Langlands.Correspondence.Laumon.SectionCoincidenceClass
import Langlands.Correspondence.Laumon.SupportedClassAdjunction
import WeilConjectures.SmoothPurity.UpperShriekSmoothBaseChange
import WeilConjectures.TraceFormula.ExceptionalKunnethFunctoriality
import WeilConjectures.TraceFormula.PointNormalizationBaseChange
import WeilConjectures.TraceFormula.PurityBaseChangeRestriction

/-!
# Base change of the class of a section

Pasting the squares for a section and its retraction gives an identity square.
Compatibility of exceptional exchange with this pasting reduces base change of
the section class to the identity square at the unit.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "L[" g "]" => boundedConstructibleUpperStar Λ ℓ g
local notation "R[" g "]" => boundedConstructibleLowerShriek ℓ g
local notation "E[" g "]" => boundedConstructibleUpperShriek ℓ g
local notation "A[" g "]" => boundedConstructibleUpperShriekAdjunction ℓ g
local notation "unit(" Z ")" => (𝟙_ (Dᵇc(Over.left Z)⟦Λ⟧))
local notation "e" => Functor.Monoidal.εIso

namespace AlgebraicGeometry.ProEtale.CondensedRing

section Identity

variable {Y Y' : Over (Spec (.of k))}
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType Y'.hom] [QuasiCompact Y'.hom] [IsSeparated Y'.hom]

/-- The proper unit class of the identity is the inverse lower shriek identity comparison. -/
lemma properUnitClass_id (Z : Over (Spec (.of k))) [LocallyOfFiniteType Z.hom]
    [QuasiCompact Z.hom] [IsSeparated Z.hom] :
    properUnitClass ℓ (𝟙 Z) = (boundedConstructibleLowerShriekId ℓ Z).inv.app unit(Z) := by
  have hi := εIso_inv_of_eq ℓ (Y := Z) (rfl : 𝟙 Z = 𝟙 Z)
  rw [properUnitClass_eq_unit_comp_map, hi, unit_map_upperStarIdOfEq]
  simp only [lowerShriekIdOfEq, NatIso.ofComponents_inv_app, Iso.trans_inv,
    eqToIso_refl, Iso.refl_inv, Category.comp_id, Iso.app_inv]

set_option backward.isDefEq.respectTransparency false in
private lemma homEquiv_lowerShriekId_hom (Z : Over (Spec (.of k))) [LocallyOfFiniteType Z.hom]
    [QuasiCompact Z.hom] [IsSeparated Z.hom] :
    (A[𝟙 Z].homEquiv unit(Z) unit(Z)) ((boundedConstructibleLowerShriekId ℓ Z).hom.app unit(Z)) =
      (boundedConstructibleUpperShriekId ℓ Z).inv.app unit(Z) := by
  have hn := (boundedConstructibleLowerShriekId ℓ Z).hom.naturality
    ((boundedConstructibleUpperShriekId ℓ Z).inv.app unit(Z))
  simp only [Functor.id_obj, Functor.id_map] at hn
  apply (A[𝟙 Z].homEquiv unit(Z) unit(Z)).symm.injective
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit, upperShriekAdjunction_id_counit_app,
    ← Category.assoc, hn, Category.assoc, Iso.inv_hom_id_app]
  simp only [Functor.id_obj, Category.comp_id]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Exceptional exchange in an identity square preserves the identity
identification at the unit, with the ordinary pullback normalized at both ends. -/
lemma upperShriekBaseChange_id_vert_unit {w : Y' ⟶ Y} (sq : IsPullback w (𝟙 Y') (𝟙 Y) w) :
    (e L[w]).hom ≫ L[w].map ((boundedConstructibleUpperShriekId ℓ Y).inv.app unit(Y)) ≫
        upperShriekBaseChange ℓ sq unit(Y) ≫ E[𝟙 Y'].map (e L[w]).inv =
      (boundedConstructibleUpperShriekId ℓ Y').inv.app unit(Y') := by
  let i := boundedConstructibleLowerShriekId ℓ Y
  let i' := boundedConstructibleLowerShriekId ℓ Y'
  have hi := map_properUnitClass_comp_lowerShriekUnitBaseChangeIso_hom ℓ sq
  rw [properUnitClass_id, properUnitClass_id] at hi
  change (e L[w]).hom ≫ L[w].map (i.inv.app unit(Y)) ≫
    (lowerShriekUnitBaseChangeIso ℓ sq).hom = i'.inv.app unit(Y') at hi
  have h : supportedClassPullback ℓ sq (M := unit(Y)) (i.hom.app unit(Y)) ≫ (e L[w]).inv =
      i'.hom.app unit(Y') := by
    rw [← cancel_epi (i'.inv.app unit(Y')), Iso.inv_hom_id_app, ← hi, supportedClassPullback_apply]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, ← L[w].map_comp_assoc, Iso.inv_hom_id_app,
      Functor.id_obj, L[w].map_id, Category.id_comp, Iso.hom_inv_id]
  have hb := homEquiv_supportedClassPullback ℓ sq (M := unit(Y)) (i.hom.app unit(Y))
  change _ = _ ≫ L[w].map ((A[𝟙 Y].homEquiv unit(Y) unit(Y)) (i.hom.app unit(Y))) ≫
    upperShriekBaseChange ℓ sq unit(Y) at hb
  rw [homEquiv_lowerShriekId_hom] at hb
  rw [← reassoc_of% hb, ← Adjunction.homEquiv_naturality_right]
  exact (congrArg (A[𝟙 Y'].homEquiv unit(Y') unit(Y')) h).trans
    (homEquiv_lowerShriekId_hom ℓ Y')

end Identity

section Pasting

variable {U U' X X' Y Y' : Over (Spec (.of k))}
  [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom]
  [LocallyOfFiniteType U'.hom] [QuasiCompact U'.hom] [IsSeparated U'.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType Y'.hom] [QuasiCompact Y'.hom] [IsSeparated Y'.hom]
  {p : X ⟶ Y} {p' : X' ⟶ Y'} {w : Y' ⟶ Y} {v : X' ⟶ X}
  {s : U ⟶ X} {s' : U' ⟶ X'} {q : U' ⟶ U} {a : U ⟶ Y} {a' : U' ⟶ Y'}

/-- Vertical pasting for exceptional exchange, with composition read through
given factorizations of the outer vertical arrows. -/
lemma upperShriekBaseChange_paste_vert_of_comp_eq
    (sqp : IsPullback v p' p w) (sqs : IsPullback q s' s v)
    (h : s ≫ p = a) (h' : s' ≫ p' = a') (sq : IsPullback q a' a w)
    (M : Dᵇc(Y.left)⟦Λ⟧) :
    upperShriekBaseChange ℓ sq M ≫
        (boundedConstructibleUpperShriekCompOfEq ℓ h').hom.app (L[w].obj M) =
      L[q].map ((boundedConstructibleUpperShriekCompOfEq ℓ h).hom.app M) ≫
        upperShriekBaseChange ℓ sqs (E[p].obj M) ≫
        E[s'].map (upperShriekBaseChange ℓ sqp M) := by
  subst a a'
  simpa only [boundedConstructibleUpperShriekCompOfEq, eqToIso_refl, Iso.refl_trans]
    using upperShriekBaseChange_paste_vert ℓ sqp sqs M

end Pasting

end AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Henniart.Laumon

variable {X X' S S' : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]
  [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
  [LocallyOfFiniteType S'.hom] [QuasiCompact S'.hom] [IsSeparated S'.hom]
  {p : X ⟶ S} {p' : X' ⟶ S'} {w : S' ⟶ S} {v : X' ⟶ X} {s : S ⟶ X} {s' : S' ⟶ X'}

lemma sectionClass_eq_upperShriekCompOfEq (h : s ≫ p = 𝟙 S) :
    sectionClass ℓ p s h = (boundedConstructibleUpperShriekId ℓ S).inv.app unit(S) ≫
      (boundedConstructibleUpperShriekCompOfEq ℓ h).hom.app unit(S) := by
  simp only [sectionClass, boundedConstructibleUpperShriekCompOfEq, Iso.trans_hom,
    NatTrans.comp_app, eqToIso.hom, eqToHom_app]

set_option backward.isDefEq.respectTransparency false in
/-- The class of a section pulls back to that of the base-changed section. -/
theorem sectionClass_baseChange (sqp : IsPullback v p' p w) (sqs : IsPullback w s' s v)
    (h : s ≫ p = 𝟙 S) (h' : s' ≫ p' = 𝟙 S') :
    (e L[w]).hom ≫ L[w].map (sectionClass ℓ p s h) ≫
        upperShriekBaseChange ℓ sqs (E[p].obj unit(S)) ≫
        E[s'].map (upperShriekBaseChange ℓ sqp unit(S) ≫ E[p'].map (e L[w]).inv) =
      sectionClass ℓ p' s' h' := by
  let sq := IsPullback.id_vert w
  have hp := upperShriekBaseChange_paste_vert_of_comp_eq ℓ sqp sqs h h' sq unit(S)
  have hn := (boundedConstructibleUpperShriekCompOfEq ℓ h').hom.naturality (e L[w]).inv
  simp only [Functor.comp_map] at hn
  simp only [sectionClass_eq_upperShriekCompOfEq, Functor.map_comp, Category.assoc]
  rw [← reassoc_of% hp, ← hn, ← Category.assoc (upperShriekBaseChange ℓ sq unit(S)),
    ← Category.assoc (L[w].map ((boundedConstructibleUpperShriekId ℓ S).inv.app unit(S))),
    ← Category.assoc (e L[w]).hom, upperShriekBaseChange_id_vert_unit ℓ sq]

end Langlands.Henniart.Laumon
