import Langlands.Ngo.Support.TraceHomologyComplement
import Langlands.Ngo.Nonstandard.CapPullResidue

/-! # Comparing the cap projection directly at a rational point -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing
open AlgebraicGeometry.ProEtale.CondensedRing
open AlgebraicGeometry.ProEtale.CondensedQbarGeometricEvaluation (fiber fieldFiber)
open scoped CategoryTheory.Obj CategoryTheory.Functor
open Langlands.Geometry.Perverse Langlands.Ngo.Nonstandard

namespace Langlands.Ngo.Support

attribute [local instance 100001] adicDerived
  WeilConjectures.instEssentiallySmallProEt_weilConjectures
  AlgebraicGeometry.ProEtale.sheafBraidedCategory localCapMonoidal localCapShift capPullMonoidal

set_option maxHeartbeats 1200000

/-- A projection to the geometric grading has the kernel computed directly
on the ordinary stalk at the point. -/
def CapPointKernel (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K] [Fact (ringChar K ≠ ℓ)]
    {X : Scheme.{u}} {r : (point K).left ⟶ X} {x : X} {y : (point K).left}
    (θ : fiber ℓ X x ≅ upperStar (Profinite.padicAlgClRingObj ℓ) r ⋙ fiber ℓ (point K).left y) : Prop :=
  ∀ (E : stalk ℓ (point K).left y (-1) ≅ pull ℓ (𝟙 (point K).left) ⋙ pointDbGrade ℓ K (-1))
    (H : Db ℓ X) (D : Db ℓ (point K).left) (v : (pull ℓ r).obj H ⟶ D),
    LinearMap.ker (traceHomologyProjection ℓ (Category.id_comp r) θ E H v) =
      LinearMap.ker (((compareStalk ℓ r θ (-1)).hom.app H ≫ (stalk ℓ (point K).left y (-1)).map v).hom)

/-- Use the algebraically closed field as a strictly Henselian local model.
Testing kernels then needs only the ordinary stalk of the homology morphism
on the point, independently of the comparison with the shifted unit. -/
def RationalCapPointStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (K : Type u) [Field K] [IsAlgClosed K] [Fact (ringChar K ≠ ℓ)]
    (S : Over (Spec (.of K))) [TopologicalSpace.NoetherianSpace S.left] (r : point K ⟶ S),
    IsStrictlyHenselianLocalRing K ∧
      Nonempty (fiber ℓ (point K).left (closedPoint K) ≅ upperStar (Profinite.padicAlgClRingObj ℓ) (𝟙 (point K).left) ⋙ fieldFiber K ℓ) ∧
      Nonempty (stalk ℓ (point K).left (closedPoint K) (-1) ≅ pull ℓ (𝟙 (point K).left) ⋙ pointDbGrade ℓ K (-1)) ∧
      ∃ hy : (r.left.residueFieldMap (closedPoint K)).hom.IsIntegral,
        let θ := capSections.residueIso ℓ r.left (closedPoint K) hy
        capSections.PreservesTensors θ ∧
        CapPointKernel ℓ (K := K) θ

end Langlands.Ngo.Support
