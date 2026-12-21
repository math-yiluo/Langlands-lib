import Langlands.GroupScheme.IntegralModel.BaseChange
import Langlands.GroupScheme.IntegralModel.BaseChangeHom
import Langlands.GroupScheme.Loop.ModelPoints
import Langlands.GroupScheme.GaloisPointRational

/-! # Projection of Laurent loops to the original integral model -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Counting
universe u

set_option maxHeartbeats 1400000 in
/-- In a tower of integral models with a change of disc coordinates, the
loop projects to the original model by the original generic identification.
Coefficient conjugation acts there by precomposition on the puncture. -/
def LoopProjectionStatement : Prop :=
  ∀ (R F A K : Type u) [CommRing R] [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F]
    [CommRing A] [IsDomain A] [Field K] [Algebra R A] [Algebra A (LaurentSeries K)]
    [IsFractionRing A (LaurentSeries K)] [Algebra F (LaurentSeries K)] [Algebra R (LaurentSeries K)]
    [IsScalarTower R A (LaurentSeries K)] [IsScalarTower R F (LaurentSeries K)]
    (G : GroupScheme (Spec (CommRingCat.of F))) (N : IntegralModel R F G)
    (b : Spec (CommRingCat.of (PowerSeries K)) ⟶ Spec (CommRingCat.of A))
    (hb : Spec.algebraMap (PowerSeries K) (LaurentSeries K) ≫ b = Spec.algebraMap A (LaurentSeries K)),
    let E := LaurentSeries K
    let B := (N.baseChange A E).baseChangeModel b hb
    let p := pullback.fst (N.baseChange A E).group.X.hom b ≫
      pullback.fst N.group.X.hom (Spec.algebraMap R A)
    let project := fun g : rationalPoints (baseChanged F E G) => (rationalLoopEquiv B g).left ≫ p
    (∀ g, project g = (baseChangeCoeffEquiv F E G g).left ≫ N.genericIso.inv.hom.hom.left ≫
      pullback.fst N.group.X.hom (Spec.algebraMap R F)) ∧
    ∀ (τ : E ≃ₐ[F] E) g, project (rationalConjugate F E G τ g) =
      Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ project g

end Langlands.Ngo.Counting
