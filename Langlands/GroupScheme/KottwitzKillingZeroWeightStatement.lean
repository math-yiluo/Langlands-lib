import Langlands.GroupScheme.KottwitzTraceReductionStatement
import Langlands.GroupScheme.Torus.Weights

/-! # Extending a comparison on the centralizers of split tori -/

noncomputable section
open AlgebraicGeometry CategoryTheory
universe u
namespace Langlands.GroupScheme
open scoped Lie.FieldLie

/-- For equal-dimensional Lie algebras of connected reductive groups, a trace
comparison of the ambient Killing forms on the zero weights of split tori
extends to one on the whole spaces. -/
def KottwitzKillingZeroWeightStatement : Prop :=
  ∀ {K : Type u} [Field K] [CharZero K]
    {G H : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (_ : IsConnectedReductive G) (_ : IsConnectedReductive H)
    (_ : Module.finrank K (Additive (lieKernel G K)) = Module.finrank K (Additive (lieKernel H K)))
    {S T : CommGroupScheme (Spec (CommRingCat.of K))}
    (_ : IsSplitTorus S.toGrp) (_ : IsSplitTorus T.toGrp) (i : S.toGrp ⟶ G) (j : T.toGrp ⟶ H)
    {r : ℕ},
    KottwitzHilbert.TraceDecomposition r
        (fun x : weightSpace i 0 => killingForm K (Additive (lieKernel G K)) x.val x.val)
        (fun y : weightSpace j 0 => killingForm K (Additive (lieKernel H K)) y.val y.val) →
      KottwitzHilbert.TraceDecomposition r
        (fun x : Additive (lieKernel G K) => killingForm K _ x x)
        (fun y : Additive (lieKernel H K) => killingForm K _ y y)

end Langlands.GroupScheme
