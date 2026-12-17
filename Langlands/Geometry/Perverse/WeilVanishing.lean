import Langlands.Geometry.Perverse.WeilTensor
import WeilConjectures.WeilSheaf.Cohomology

/-! # Vanishing after forgetting the Weil structure -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

/-- The absence of fixed sections forces geometric vanishing of maps from the
constant complex, and analogously for maps between two complexes using internal
Hom. For mixed complexes a strict gap in the shifted weight bounds suffices. -/
def WeilVanishingStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (X : Scheme.{u}) [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    [QuasiCompact (X ↘ Spec (.of k))],
    (∀ [QuasiSeparated (X ↘ Spec (.of k))] (N : WeilComplex k ℓ X),
      (∀ x, (N.cohomology 0).frobenius x = x → x = 0) →
      ∀ f : WeilComplex.singleComplex 0 (WeilSheaf.adicConstant k ℓ X) ⟶ N,
        WeilComplex.forget.map f = 0) ∧
    ∀ [IsSeparated (X ↘ Spec (.of k))] (K M : WeilComplex k ℓ X),
      ((∀ x, ((weilHom K M).cohomology 0).frobenius x = x → x = 0) →
        ∀ f : K ⟶ M, WeilComplex.forget.map f = 0) ∧
      ∀ (ι : PadicAlgCl ℓ →+* ℂ) (v w : ℝ) (i : ℤ),
        K.IsMixedOfWeightsAtMost ι v → WeilWeightGE ι w M → v < w + i →
        ∀ f : K ⟶ M⟦i⟧, WeilComplex.forget.map f = 0

end Langlands.Geometry.Perverse
