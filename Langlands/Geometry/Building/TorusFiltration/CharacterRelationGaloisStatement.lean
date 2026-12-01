import Langlands.Geometry.Building.TorusFiltration.GeometricTorusDifference
import Langlands.GroupScheme.Lie.WeightSupportGalois
import Langlands.GroupScheme.GaloisPointRational

/-! # Galois invariance of the geometric character relation: statement -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable
open scoped NNReal

namespace Langlands.Geometry.Building

/-- Let `F` be a nonarchimedean local field, `K = inertiaFixedField F` its maximal
unramified extension inside `SeparableClosure F`, `O = fixedFieldIntegers F`, and `S` a
commutative group scheme over `F` with affine structure morphism, with base change
`T = torusUnramifiedBaseChange F S` to `K`. For every `σ ∈ Gal(K/F)`, every depth `s`,
every `g ∈ T(K)` and every `X ∈ Lie(T)` (`GenericLie O T.toGrp`), if
`TorusMoyPrasadCharacterRelation F T s g X` holds, then it holds for the conjugate point
`rationalConjugate F K S.toGrp σ g` and the conjugate tangent vector obtained from
`X` by the semilinear map `Lie.baseChangeGaloisEquiv F K S.toGrp σ`, read through
`GenericLie.equiv`. -/
def TorusMoyPrasadCharacterRelationGaloisStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (S : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffineHom S.toGrp.X.hom],
    haveI : IsAffineHom (torusUnramifiedBaseChange F S).toGrp.X.hom := by
      change IsAffineHom (pullback.snd S.toGrp.X.hom (baseMap F (inertiaFixedField F)))
      infer_instance
    ∀ (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F) (s : ℝ≥0)
      (g : rationalPoints (torusUnramifiedBaseChange F S).toGrp)
      (X : GenericLie (fixedFieldIntegers F) (torusUnramifiedBaseChange F S).toGrp),
      TorusMoyPrasadCharacterRelation F (torusUnramifiedBaseChange F S) s g X →
        TorusMoyPrasadCharacterRelation F (torusUnramifiedBaseChange F S) s
          (rationalConjugate F (inertiaFixedField F) S.toGrp σ g)
          ((GenericLie.equiv (fixedFieldIntegers F) (torusUnramifiedBaseChange F S).toGrp).symm
            (Lie.baseChangeGaloisEquiv F (inertiaFixedField F) S.toGrp σ
              (GenericLie.equiv (fixedFieldIntegers F)
                (torusUnramifiedBaseChange F S).toGrp X)))

end Langlands.Geometry.Building
