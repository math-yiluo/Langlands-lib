import Langlands.Geometry.Perverse.WeilMixed

/-! # Generation of mixed Weil complexes by punctually pure sheaves -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.Obj

namespace Langlands.Geometry.Perverse

/-- Ordinary cohomology generates a bounded complex. Mixedness is equivalent both
to mixedness in every degree and to membership in every strictly full triangulated
subcategory containing the punctually pure sheaves. -/
def MixedGenerationStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ι : PadicAlgCl ℓ →+* ℂ) (X : Scheme.{u}) [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] (K : WeilComplex k ℓ X),
    (∀ (P : ObjectProperty (WeilComplex k ℓ X)) [P.IsTriangulated]
      [P.IsClosedUnderIsomorphisms],
      (∀ b : ℤ, P (WeilSheaf.toComplex.obj ((WeilComplex.homologySheaf b).obj K))) → P K) ∧
    (WeilMixed ι K ↔ ∀ b : ℤ, ((WeilComplex.homologySheaf b).obj K).IsMixed ι) ∧
    (WeilMixed ι K ↔ ∀ (P : ObjectProperty (WeilComplex k ℓ X)) [P.IsTriangulated]
      [P.IsClosedUnderIsomorphisms], (∀ (G : WeilSheaf k ℓ X) (v : ℝ),
        G.IsPunctuallyPureOfWeight ι v → P (WeilSheaf.toComplex.obj G)) → P K)

end Langlands.Geometry.Perverse
