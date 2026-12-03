import Langlands.Geometry.Building.TorusFiltration.WeaklyInducedMoyPrasad
import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.Lie.WeightSupportGalois

/-! # Galois equivariance of the comparison for weakly induced tori -/

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable
open scoped NNReal

namespace Langlands.Geometry.Building

/-- The minimal congruent comparison on a weakly induced unramified base
change commutes with the coefficient Galois action at `0 < r ≤ s ≤ 2r`.
Conjugating representatives of matching point and Lie classes preserves
their depth-`r` memberships and their correspondence under the comparison. -/
def WeaklyInducedMoyPrasadGaloisStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (S : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine S.X.left]
    [IsAffine (torusUnramifiedBaseChange F S).X.left] (hS : IsTorus S.toGrp),
    let K := inertiaFixedField F
    let O := fixedFieldIntegers F
    let T := torusUnramifiedBaseChange F S
    let hT : IsTorus T.toGrp := IsTorus.baseChange hS
    ∀ (hWeak : IsWeaklyInducedTorus F T) (r s : ℝ≥0) (hr : 0 < r) (hrs : r ≤ s)
      (hs : s ≤ 2 * r) (σ : K ≃ₐ[F] K)
      (g : minimalCongruentPoints F T hT r) (X : minimalCongruentLie F T hT r),
      minimalCongruentMoyPrasadOfWeaklyInduced F T hT r s hr hrs hs hWeak
          (QuotientGroup.mk g) = Multiplicative.ofAdd (Submodule.Quotient.mk X) →
        ∃ (hg : rationalConjugate F K S.toGrp σ g.val ∈ minimalCongruentPoints F T hT r)
          (hX : (GenericLie.equiv O T.toGrp).symm
              (Lie.baseChangeGaloisEquiv F K S.toGrp σ (GenericLie.equiv O T.toGrp X.val)) ∈
            minimalCongruentLie F T hT r),
          minimalCongruentMoyPrasadOfWeaklyInduced F T hT r s hr hrs hs hWeak
              (QuotientGroup.mk ⟨_, hg⟩) =
            Multiplicative.ofAdd (Submodule.Quotient.mk ⟨_, hX⟩)

end Langlands.Geometry.Building
