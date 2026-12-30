import Langlands.Ngo.Nonstandard.CapMapUpper
import Langlands.Ngo.Support.CapClassRange
import Langlands.Ngo.Support.GeometricCaps

/-! # Stalk cap operators from a prescribed geometric image -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber fieldFiber)
open scoped CategoryTheory.Obj CategoryTheory.Functor DirectSum
open Langlands.Geometry.Perverse Langlands.Ngo.Nonstandard

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal localCapShift capPullMonoidal

/-- Sum the degree minus one maps on the geometric fibre. -/
def pointCapTotal (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [Fact (ringChar K ≠ ℓ)]
    {A : Db ℓ (point K).left} (f : A ⟶ A⟦(-1 : ℤ)⟧) :
    Module.End (PadicAlgCl ℓ) (pointTotal ℓ K A) :=
  let G := fun m => ((pointDbGrade ℓ K m).obj A : Type (u+1))
  DirectSum.toModule (PadicAlgCl ℓ) ℤ _ fun m =>
    (DirectSum.lof (PadicAlgCl ℓ) ℤ G (m - 1)).comp (pointCapMap ℓ K f m).hom

/-- Map geometric homology to the ambient stalk via the specified degree
minus one comparison and the inverse of the pointed pullback isomorphism. -/
def geometricCapMap (ℓ : ℕ) [Fact ℓ.Prime] {X Y : Scheme.{u}} {x : X} {y : Y}
    (g : Y ⟶ X) (θ : fiber ℓ X x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙ fiber ℓ Y y)
    {K : Type u} [Field K] [Fact (ringChar K ≠ ℓ)] (h : (point K).left ⟶ Y)
    (e : stalk ℓ Y y (-1) ≅ pull ℓ h ⋙ pointDbGrade ℓ K (-1))
    (H : Db ℓ X) {P : Db ℓ (point K).left} (l : P ⟶ (pull ℓ h).obj ((pull ℓ g).obj H)) :
    (pointDbGrade ℓ K (-1)).obj P →ₗ[PadicAlgCl ℓ] stalkSpace ℓ H x (-1) :=
  ((pointDbGrade ℓ K (-1)).map l ≫ e.inv.app ((pull ℓ g).obj H) ≫
    (compareStalk ℓ g θ (-1)).inv.app H).hom

/-- A single identification of the total stalk with the geometric cohomology
transports cap operators for all geometric homology maps and all classes.
Each operator comes from a stalk vector in the specified image. -/
def GeometricCapImageStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (R : Type u) [CommRing R] [IsStrictlyHenselianLocalRing R]
    [TopologicalSpace.NoetherianSpace (Spec (.of R))] (K : Type u) [Field K]
    [IsAlgClosed K] [Fact (ringChar K ≠ ℓ)] (h : (point K).left ⟶ Spec (.of R)),
    (fiber ℓ (Spec (.of R)) (closedPoint R) ≅
      upperStar (Profinite.padicAlgClRingObj ℓ) h ⋙ fieldFiber K ℓ) →
    ∀ (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X] (x : X) (g : Spec (.of R) ⟶ X)
      (θ : fiber ℓ X x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙
        fiber ℓ (Spec (.of R)) (closedPoint R)), capSections.PreservesTensors θ →
    ∀ (H A : Db ℓ X) (c : H ⊗ A ⟶ A),
    let B := (pull ℓ h).obj ((pull ℓ g).obj A)
    ∃ U : stalkTotal ℓ A x ≃ₗ[PadicAlgCl ℓ] pointTotal ℓ K B,
      ∀ (e : stalk ℓ (Spec (.of R)) (closedPoint R) (-1) ≅ pull ℓ h ⋙ pointDbGrade ℓ K (-1))
        (P : Db ℓ (point K).left) (l : P ⟶ (pull ℓ h).obj ((pull ℓ g).obj H))
        (b : (𝟙_ (Db ℓ (point K).left)) ⟦(1 : ℤ)⟧ ⟶ P),
      let d := l ▷ B ≫ pullCapAction ℓ h (pullCapAction ℓ g c)
      ∃ w : (pointDbGrade ℓ K (-1)).obj P, ∀ z : stalkTotal ℓ A x,
        U (derivedCap c x (geometricCapMap ℓ g θ h e H l w) z) =
          pointCapTotal ℓ K (capGenerator ℓ d b) (U z)

end Langlands.Ngo.Support
