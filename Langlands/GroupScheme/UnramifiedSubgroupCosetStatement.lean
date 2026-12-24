import Langlands.GroupScheme.UnramifiedIntegralCosetDescentRational
import Langlands.GroupScheme.IntegralModel.ConnectedFibreDescent

/-! # Rational descent for integral cosets of subgroups -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.GroupScheme

open Langlands.LocalGalois.Separable GaloisPointComparison

/-- An integral subgroup of the maximal unramified points with a smooth
connected-fibre model and stable integral points has rational representatives
for its Galois-stable cosets in an ambient affine group. -/
def UnramifiedSubgroupCosetStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom]
    (H : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom H.X.hom]
    (j : H ⟶ G) [Mono j.hom.hom]
    (N : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F)
      (baseChanged F (inertiaFixedField F) H)),
    N.IsSmooth → N.HasConnectedFibres →
    (∀ σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F, ∀ h ∈ N.integralPoints,
      rationalConjugate F (inertiaFixedField F) H σ h ∈ N.integralPoints) →
    HasRationalCosetRepresentatives F (inertiaFixedField F) G
      (N.integralPoints.map (rationalPoints.map
        ((GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map j)))

end Langlands.GroupScheme
