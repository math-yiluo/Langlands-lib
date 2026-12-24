import Langlands.Ngo.Support.LocalCapLift
import Langlands.Ngo.Support.PointGrading

/-! # Geometric point model for ordinary stalks with degree minus one operators -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber fieldFiber)
open scoped CategoryTheory.Obj CategoryTheory.Functor
open Langlands.Geometry.Perverse

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures

section

variable (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [Fact (ringChar K ≠ ℓ)]

/-- Degree `m` on the geometric fibre uses source shift `-m`. -/
def pointDbGrade (m : ℤ) : Db ℓ (point K).left ⥤ ModuleCat.{u+1} (PadicAlgCl ℓ) :=
  (ProEtale.boundedConstructible (coeff ℓ (point K).left)).ι ⋙ gradedHom ℓ K (-m)

/-- Shift a representative by one, using the given relation of its source indices. -/
def pointShiftUp (i j : ℤ) (h : i = j - 1) :
    gradedHom ℓ K i ≅ shiftFunctor _ (1 : ℤ) ⋙ gradedHom ℓ K j := by
  subst i
  exact NatIso.ofComponents (fun A =>
    (LinearEquiv.ofBijective _ (bijective_gradedHomShift ℓ K j A)).toModuleIso)
    (fun {A B} f => by
      ext x
      exact gradedHomShift_map ℓ K j f x)

/-- Shift a map to `A[-1]` by one and cancel the two shifts of the target. -/
def pointCapShift (m : ℤ) :
    shiftFunctor _ (-1 : ℤ) ⋙ pointDbGrade ℓ K m ≅ pointDbGrade ℓ K (m - 1) :=
  let I := (ProEtale.boundedConstructible (coeff ℓ (point K).left)).ι
  let e := shiftEquiv (DerivedCategory (PointMod ℓ K)) (1 : ℤ)
  Functor.isoWhiskerRight (I.commShiftIso (-1 : ℤ)) (gradedHom ℓ K (-m)) ≪≫
    Functor.isoWhiskerLeft (I ⋙ shiftFunctor _ (-1 : ℤ))
      (pointShiftUp ℓ K (-m) (-(m - 1)) (by omega)) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft I e.counitIso) (gradedHom ℓ K (-(m - 1)))

/-- The map on graded unit morphisms induced by a degree minus one operator. -/
def pointCapMap {A : Db ℓ (point K).left} (f : A ⟶ A⟦(-1 : ℤ)⟧) (m : ℤ) :
    (pointDbGrade ℓ K m).obj A ⟶ (pointDbGrade ℓ K (m - 1)).obj A :=
  (pointDbGrade ℓ K m).map f ≫ (pointCapShift ℓ K m).hom.app A

end

/-- There is one system of natural isomorphisms for all operators, compatible
with transport along any pointed base change to the local base. -/
def CapStalkComparisonStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (Y : Scheme.{u}) [TopologicalSpace.NoetherianSpace Y]
    (y : Y) (K : Type u) [Field K] [IsAlgClosed K] [Fact (ringChar K ≠ ℓ)]
    (h : (point K).left ⟶ Y),
    (fiber ℓ Y y ≅ upperStar (Profinite.padicAlgClRingObj ℓ) h ⋙ fieldFiber K ℓ) →
    ∃ e : ∀ m, stalk ℓ Y y m ≅ pull ℓ h ⋙ pointDbGrade ℓ K m,
    ∀ (X : Scheme.{u}) (x : X) (g : Y ⟶ X)
      (θ : fiber ℓ X x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y y)
      (A : Db ℓ X) (f : (pull ℓ g).obj A ⟶ ((pull ℓ g).obj A) ⟦(-1 : ℤ)⟧) (m : ℤ),
      let u := fun n => (compareStalk ℓ g θ n).hom.app A ≫ (e n).hom.app ((pull ℓ g).obj A)
      localCapMap ℓ g θ A f m ≫ u (m - 1) = u m ≫
        pointCapMap ℓ K ((pull ℓ h).map f ≫ ((pull ℓ h).commShiftIso (-1 : ℤ)).hom.app _) m

end Langlands.Ngo.Support
