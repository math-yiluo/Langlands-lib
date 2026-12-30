import Langlands.Ngo.Support.GeometricCapImage
import Langlands.Ngo.Support.CapProjection
import Langlands.Ngo.Support.InvariantCaps

/-! # The polarized quotient from a geometric product comparison -/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber fieldFiber)
open scoped CategoryTheory.Obj CategoryTheory.Functor
open Langlands.Geometry.Perverse Langlands.Ngo.Nonstandard Langlands.AlgebraicGeometry

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal localCapShift capPullMonoidal

/-- If the geometric homology maps isomorphically onto the quotient by the
radical, a free first factor and an invariant product comparison yield
coordinates on this quotient realizing the stalk cap product model. -/
def PolarizedCapModelStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (R : Type u) [CommRing R] [IsStrictlyHenselianLocalRing R]
    [TopologicalSpace.NoetherianSpace (Spec (.of R))] (K : Type u) [Field K]
    [IsAlgClosed K] [Fact (ringChar K ≠ ℓ)] (h : (point K).left ⟶ Spec (.of R)),
    (fiber ℓ (Spec (.of R)) (closedPoint R) ≅
      upperStar (Profinite.padicAlgClRingObj ℓ) h ⋙ fieldFiber K ℓ) →
    ∀ (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X] (x : X) (g : Spec (.of R) ⟶ X)
      (θ : fiber ℓ X x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) g ⋙
        fiber ℓ (Spec (.of R)) (closedPoint R)), capSections.PreservesTensors θ →
    ∀ (H A : Db ℓ X) (c : H ⊗ A ⟶ A)
      (ω : CondensedQbarPairing ℓ X ((ordinary ℓ X (-1)).obj H))
      (e : stalk ℓ (Spec (.of R)) (closedPoint R) (-1) ≅ pull ℓ h ⋙ pointDbGrade ℓ K (-1))
      (W : Db ℓ (point K).left) (l : W ⟶ (pull ℓ h).obj ((pull ℓ g).obj H)),
    let F := PadicAlgCl ℓ
    let V := ((pointDbGrade ℓ K (-1)).obj W : Type (u+1))
    let T := stalkSpace ℓ H x (-1)
    let j := geometricCapMap ℓ g θ h e H l
    let B := (pull ℓ h).obj ((pull ℓ g).obj A)
    ∀ [Module.Finite F V] (p : T →ₗ[F] V), IsRadicalProjection ω x p → Function.Bijective (p.comp j) →
    ∀ (P : Type (u+1)) [AddCommGroup P] [Module F P] [Module.Finite F P]
      [Module (ExteriorAlgebra F V) P] [IsScalarTower F (ExteriorAlgebra F V) P]
      [Module.Free (ExteriorAlgebra F V) P] (D : V → Module.End F P),
      (∀ v z, D v z = ExteriorAlgebra.ι F v • z) →
      InvariantCapComparison ℓ (l ▷ B ≫ pullCapAction ℓ h (pullCapAction ℓ g c)) D →
      ∃ q : T →ₗ[F] V, IsRadicalProjection ω x q ∧ HasCapProductModel c x q

end Langlands.Ngo.Support
