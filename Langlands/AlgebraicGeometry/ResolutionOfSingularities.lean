import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Basic.Complex.Basic

/-! # Resolution of singularities over `ℂ`

`ResolutionOfSingularitiesStatement` is the part of Hironaka's resolution of singularities in
the form of Kollár, *Resolution of singularities – Seattle lecture*, arXiv:math/0508332v3,
Theorem 36 (Resolution of singularities, III), that concerns a single scheme of finite type
over `ℂ`: there is a smooth `P'` with a proper morphism `π : P' ⟶ P` that is an isomorphism
over the smooth locus of `P`, and the inverse image of a dense open subscheme of the smooth
locus is dense in `P'`. This file states it and does not prove it. -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.AlgebraicGeometry

/-- Resolution of singularities over `ℂ` (Kollár, Theorem 36, conditions (1)–(3), without
functoriality): for every scheme `P` of finite type over `ℂ` there are a smooth scheme `P'`
over `ℂ` and a proper morphism `π : P' ⟶ P` over `ℂ` such that, for every open subscheme `U`
of `P` that is smooth over `ℂ`, the restriction `π ⁻¹ U ⟶ U` is an isomorphism, and
`π ⁻¹ U` is dense in `P'` when `U` is dense in `P`. -/
def ResolutionOfSingularitiesStatement : Prop :=
  ∀ (P : Over (Spec (.of ℂ))) [LocallyOfFiniteType P.hom] [QuasiCompact P.hom],
    ∃ (P' : Over (Spec (.of ℂ))) (_ : Smooth P'.hom) (π : P' ⟶ P) (_ : IsProper π.left),
      ∀ U : P.left.Opens, Smooth (U.ι ≫ P.hom) →
        IsIso (π.left ∣_ U) ∧
          (Dense (U : Set P.left) → Dense ((π.left ⁻¹ᵁ U : P'.left.Opens) : Set P'.left))

end Langlands.AlgebraicGeometry
