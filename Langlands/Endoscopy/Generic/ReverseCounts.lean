import Langlands.Endoscopy.Generic.CartanDisintegration

/-! # Averaging the rational classes of a reverse fibre -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel LieTrace WeylRows
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances

universe u v

/-- If the reverse image is a union of stable classes and the weight is stable
in the target variable, the reverse average counts each such class once. -/
def ReverseCountsStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (D : OrdinaryData G H) (x : Space G) (R : Reverse K D x)
    {J : Type v} [Fintype J] (y : J → Space H) (b : Space H → ℂ),
    (∀ j, D.image (y j) x) →
    (∀ w, D.image w x → ∃! j, w ∈ LieKernel.stable H K (y j)) →
    (∀ j w, w ∈ LieKernel.stable H K (y j) → D.Δ w x = D.Δ (y j) x) →
    (∀ j w, w ∈ LieKernel.stable H K (y j) → b w = b (y j)) →
    reverseWeight R b = ∑ j, D.Δ (y j) x * b (y j)

end Langlands.Endoscopy.Generic
