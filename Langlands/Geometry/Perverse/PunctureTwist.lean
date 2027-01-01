import Langlands.Geometry.Perverse.KummerOver
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.OpenImmersionProjection

/-! # Pulling back and twisting a punctured extension by zero -/

noncomputable section
universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open AlgebraicGeometry.ProEtale.CondensedRing Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Geometry.Perverse.WeightAmplification

attribute [local instance 30000] adicDerived
set_option backward.isDefEq.respectTransparency false

variable {ℓ : ℕ} [Fact ℓ.Prime]
local notation "Λ" => Profinite.padicAlgClRingObj ℓ

section
variable {X Y Z S : Scheme.{u}}

def pullTwice (f : X ⟶ Y) (g : Y ⟶ Z) (A : Db ℓ Z) :
    (pull ℓ f).obj ((pull ℓ g).obj A) ≅ (pull ℓ (f ≫ g)).obj A :=
  ObjectProperty.isoMk _ ((leftDerivedUpperStarComp Λ f g).symm.app A.obj)

def pullSquare {f : X ⟶ Y} {g : Y ⟶ Z} {p : X ⟶ S} {q : S ⟶ Z}
    (h : f ≫ g = p ≫ q) (A : Db ℓ Z) :
    (pull ℓ f).obj ((pull ℓ g).obj A) ≅ (pull ℓ p).obj ((pull ℓ q).obj A) :=
  pullTwice f g A ≪≫ eqToIso (by rw [h]) ≪≫ (pullTwice p q A).symm

lemma dualizable_pull (f : X ⟶ Y) {A : Db ℓ Y} (h : IsDualizable A.obj) :
    IsDualizable ((pull ℓ f).obj A).obj := h.map L((f)^*⟦Λ⟧)

lemma dualizable_iso {A B : Db ℓ Y} (e : A ≅ B) (h : IsDualizable A.obj) :
    IsDualizable B.obj := IsDualizable.of_iso ((ProEtale.boundedConstructible _).ι.mapIso e) h

end

variable {k : Type u} [Field k] [Fact (ringChar k ≠ ℓ)] [Fact (ringChar k).Prime]
    {X Y U V : Over (Spec (.of k))}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom]
    [LocallyOfFiniteType V.hom] [QuasiCompact V.hom] [IsSeparated V.hom]

def pullPair (f : X ⟶ Y) (A B : Db ℓ Y.left) :
    (pull ℓ f.left).obj (A ⊗ B) ≅ (pull ℓ f.left).obj A ⊗ (pull ℓ f.left).obj B :=
  ObjectProperty.isoMk _ (Functor.Monoidal.μIso L((f.left)^*⟦Λ⟧) A.obj B.obj).symm

omit [Fact (ringChar k).Prime] [IsSeparated Y.hom] in
lemma dualizable_pair {W : Scheme.{u}} (f : W ⟶ Y.left) {A B : Db ℓ Y.left}
    (ha : IsDualizable ((pull ℓ f).obj A).obj) (hb : IsDualizable B.obj) :
    IsDualizable ((pull ℓ f).obj (A ⊗ B)).obj :=
  IsDualizable.of_iso (Functor.Monoidal.μIso L((f)^*⟦Λ⟧) A.obj B.obj)
    (ha.tensorObj (dualizable_pull f hb))

private def openTensor (j : U ⟶ Y) [IsOpenImmersion j.left] (B : Db ℓ U.left) (P : Db ℓ Y.left) :
    (boundedConstructibleLowerShriek ℓ j).obj B ⊗ P ≅
      (boundedConstructibleLowerShriek ℓ j).obj (B ⊗ (pull ℓ j.left).obj P) := by
  let e := boundedConstructibleLowerShriekIsoOpenImmersionLowerShriek ℓ j
  refine whiskerRightIso (e.app B) P ≪≫ ?_ ≪≫ e.symm.app _
  exact ObjectProperty.isoMk _ (asIso (((openImmersionProjectionComparison' Λ j.left).app
    B.obj).app P.obj)).symm

private def swapLast (A B C : Db ℓ U.left) : (A ⊗ B) ⊗ C ≅ (A ⊗ C) ⊗ B :=
  (α_ A B C) ≪≫ whiskerLeftIso A (β_ B C) ≪≫ (α_ A C B).symm

set_option maxHeartbeats 1200000 in
/-- Compact base change and the open projection formula put a new tensor
factor into the original complex before restriction to the punctured line. -/
def openTwistIso {j : U ⟶ Y} {g : X ⟶ Y} {a : V ⟶ U} {i : V ⟶ X}
    [IsOpenImmersion i.left] (sq : IsPullback a i j g) {Z : Scheme.{u}} (b : U.left ⟶ Z)
    (A : Db ℓ Y.left) (K : Db ℓ Z) (P : Db ℓ X.left) :
    (pull ℓ g.left).obj ((boundedConstructibleLowerShriek ℓ j).obj
      ((pull ℓ j.left).obj A ⊗ (pull ℓ b).obj K)) ⊗ P ≅
    (boundedConstructibleLowerShriek ℓ i).obj
      ((pull ℓ i.left).obj ((pull ℓ g.left).obj A ⊗ P) ⊗ (pull ℓ (a.left ≫ b)).obj K) := by
  have := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
  let e := (asIso (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq)).app
    ((pull ℓ j.left).obj A ⊗ (pull ℓ b).obj K)
  let h : a.left ≫ j.left = i.left ≫ g.left := (sq.map (Over.forget _)).w
  refine whiskerRightIso e P ≪≫ openTensor i _ P ≪≫
    (boundedConstructibleLowerShriek ℓ i).mapIso ?_
  refine whiskerRightIso (pullPair a _ _) _ ≪≫ swapLast _ _ _ ≪≫ tensorIso ?_ (pullTwice a.left b K)
  exact whiskerRightIso (pullSquare h A) _ ≪≫ (pullPair i _ P).symm

end Langlands.Geometry.Perverse.WeightAmplification
