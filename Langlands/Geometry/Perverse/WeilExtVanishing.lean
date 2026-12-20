import Langlands.Geometry.Perverse.WeilVanishing

/-! # Vanishing in the derived category of Weil sheaves -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

/-- Two fixed-vector tests suffice for vanishing in the derived Weil category.
Both tests hold under a shifted weight gap strictly greater than one. -/
def WeilExtVanishingStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [QuasiCompact (X ↘ Spec (.of k))],
    (∀ [QuasiSeparated (X ↘ Spec (.of k))] (N : WeilComplex k ℓ X),
      (∀ x, (N.cohomology 0).frobenius x = x → x = 0) →
      (∀ x, (N.cohomology (-1)).frobenius x = x → x = 0) →
      ∀ f : WeilComplex.singleComplex 0 (WeilSheaf.adicConstant k ℓ X) ⟶ N, f = 0) ∧
    ∀ [IsSeparated (X ↘ Spec (.of k))] (K M : WeilComplex k ℓ X),
      ((∀ x, ((weilHom K M).cohomology 0).frobenius x = x → x = 0) →
        (∀ x, ((weilHom K M).cohomology (-1)).frobenius x = x → x = 0) →
        ∀ f : K ⟶ M, f = 0) ∧
      ∀ (ι : PadicAlgCl ℓ →+* ℂ) (v w : ℝ) (i : ℤ),
        K.IsMixedOfWeightsAtMost ι v → WeilWeightGE ι w M → v + 1 < w + i →
        ∀ f : K ⟶ M⟦i⟧, f = 0

end Langlands.Geometry.Perverse
