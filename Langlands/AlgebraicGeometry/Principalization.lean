import Langlands.AlgebraicGeometry.NormalCrossingsComplement

/-! # Principalization of ideals over `ℂ`, in the form of supports

`PrincipalizationStatement` is the consequence of Kollár's principalization theorem
(*Resolution of singularities – Seattle lecture*, arXiv:math/0508332v3, Theorem 35,
Principalization, IV) for smooth schemes of finite type over `ℂ` and an empty divisor `E`,
stated for the open complement `V` of the cosupport of the ideal: there is a smooth `R` with a
proper morphism `π : R ⟶ Y` that is an isomorphism over `V` and such that `π ⁻¹ V` is the
complement of a strict normal crossings divisor in `R`. This file states it and does not
prove it. -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

/-- Principalization over `ℂ` in the form of supports (Kollár, Theorem 35, conditions (2) and
(3), with `E = ∅` and without functoriality): let `Y` be a smooth scheme of finite type over
`ℂ` and `V` a dense open subscheme of `Y`. Then there are a smooth scheme `R` over `ℂ` and a
proper morphism `π : R ⟶ Y` over `ℂ` such that the restriction `π ⁻¹ V ⟶ V` is an
isomorphism and the inclusion of `π ⁻¹ V` into `R` is the complement of a strict normal
crossings divisor, in the sense of `IsStrictNormalCrossingsComplement`. -/
def PrincipalizationStatement : Prop :=
  ∀ (Y : Over (Spec (.of ℂ))) [Smooth Y.hom] [QuasiCompact Y.hom] (V : Y.left.Opens),
    Dense (V : Set Y.left) →
      ∃ (R : Over (Spec (.of ℂ))) (_ : Smooth R.hom) (π : R ⟶ Y) (_ : IsProper π.left),
        IsIso (π.left ∣_ V) ∧
          IsStrictNormalCrossingsComplement
            (Over.homMk (π.left ⁻¹ᵁ V).ι rfl :
              Over.mk ((π.left ⁻¹ᵁ V).ι ≫ R.hom) ⟶ R)

end Langlands.AlgebraicGeometry
