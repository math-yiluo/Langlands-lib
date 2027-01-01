import Langlands.GroupScheme.KottwitzKillingZeroWeightStatement
import Langlands.GroupScheme.Lie.CentralDerivedSumStatement
import Langlands.GroupScheme.Rational.TorusCentralizer

/-! # Comparing Killing forms through centralizers of split tori -/

noncomputable section
universe u
open AlgebraicGeometry CategoryTheory

namespace Langlands.GroupScheme
open scoped Lie.FieldLie
open KottwitzHilbert

/-- On the centralizers of split tori, assume the centers have been identified
with matching ambient Killing forms and the simply connected derived covers
have been presented as products with pairwise trace comparisons. Then the
ambient Killing forms have a trace comparison of the total index. -/
def KottwitzKillingCentralizersStatement : Prop :=
  ∀ {K : Type u} [Field K] [CharZero K]
    {G H M N Z D E : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom Z.X.hom]
    {S T : CommGroupScheme (Spec (CommRingCat.of K))}
    (i : S.toGrp ⟶ G) (j : T.toGrp ⟶ H)
    (m : M ⟶ G) (n : N ⟶ H) (z : Z ⟶ M) (w : Z ⟶ N)
    {I : Type u} [Fintype I] (C B : I → GroupScheme (Spec (CommRingCat.of K)))
    [∀ t, IsAffineHom (C t).X.hom] [∀ t, IsAffineHom (B t).X.hom]
    (d : D ⟶ M) (p : pi C ⟶ D) (e : E ⟶ N) (q : pi B ⟶ E) (r : I → ℕ),
    IsConnectedReductive G → IsConnectedReductive H →
    Module.finrank K (Additive (lieKernel G K)) = Module.finrank K (Additive (lieKernel H K)) →
    IsSplitTorus S.toGrp → IsSplitTorus T.toGrp →
    (torusCentralizer i).IsRepresentedBy m → (torusCentralizer j).IsRepresentedBy n →
    IsSchemeTheoreticCenter z → IsSchemeTheoreticCenter w →
    IsSimplyConnectedDerivedCover d p → IsSimplyConnectedDerivedCover e q →
    let a := Lie.targetMapLinear (z ≫ m) K
    let b := Lie.targetMapLinear (w ≫ n) K
    let f := fun t => Lie.targetMapLinear (piFactorInclusionHom C t ≫ p ≫ d ≫ m) K
    let g := fun t => Lie.targetMapLinear (piFactorInclusionHom B t ≫ q ≫ e ≫ n) K
    (∀ x, killingForm K (Additive (lieKernel G K)) (a x) (a x) =
      killingForm K (Additive (lieKernel H K)) (b x) (b x)) →
    (∀ t, TraceDecomposition (r t)
      (fun x => killingForm K (Additive (lieKernel G K)) (f t x) (f t x))
      (fun y => killingForm K (Additive (lieKernel H K)) (g t y) (g t y))) →
    TraceDecomposition (∑ t, r t)
      (fun x : Additive (lieKernel G K) => killingForm K _ x x)
      (fun y : Additive (lieKernel H K) => killingForm K _ y y)

end Langlands.GroupScheme
