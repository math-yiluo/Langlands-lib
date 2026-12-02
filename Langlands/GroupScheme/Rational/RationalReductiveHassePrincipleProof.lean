import Langlands.GroupScheme.Rational.RationalReductiveHassePrincipleReduction
import Langlands.GroupScheme.Rational.SimplyConnectedRealPlacesKernelReduction
import Langlands.GroupScheme.Rational.SimplyConnectedHasseAbsolute
import Langlands.GroupScheme.Rational.NumberFieldAbsolutelyAlmostSimpleHasseKernelProof
import Langlands.GroupScheme.Rational.RealApproximationProof
import Langlands.GroupScheme.Torus.Geometry
import Langlands.GroupScheme.CocycleBaseChangeTriviality

/-! # The Hasse principle for reductive groups over `ℚ` with simply connected derived group

Real-place injectivity and real approximation for tori supply the two premises of
`rationalReductiveHassePrincipleReduction`. The first premise follows by comparing a
cocycle with the identity coboundary at the unique infinite place of `ℚ`.
-/

noncomputable section

open Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

/-- **Hasse principle for reductive groups over `ℚ`** (Milne, *Algebraic Groups*,
Theorem 25.71). Let `G` be a connected reductive group over `ℚ` whose derived group is simply
connected, and let `T` be the quotient of `G` by its derived group. If `T` satisfies the Hasse
principle for `H¹`, so does `G`. -/
theorem rationalReductiveHassePrinciple : RationalReductiveHassePrincipleStatement := by
  refine rationalReductiveHassePrincipleReduction ?_ ?_
  · intro H hH L _ _ _ _ ξ hξ
    have hinj : SimplyConnectedRealPlacesInjectivityStatement.{0} :=
      simplyConnectedRealPlacesInjectivity_of_galoisHasseKernel
        (numberFieldSimplyConnectedGaloisHasseKernel_of_absolute
          numberFieldAbsolutelyAlmostSimpleSimplyConnectedGaloisHasseKernel)
    let ζ : Cocycle H (ringTest ℚ L) := Cocycle.coboundary 1
    have hζ : ζ.IsTrivial := ⟨1, fun _ _ => rfl⟩
    have hcoh : ξ.Cohomologous ζ := by
      refine hinj ℚ H hH L ξ ζ ?_
      intro w _
      obtain rfl : w = Rat.infinitePlace := Subsingleton.elim _ _
      exact Cocycle.IsTrivial.cohomologous hξ (hζ.baseChange _ _ _)
    obtain ⟨f, hf⟩ := hcoh
    exact Cocycle.IsTrivial.of_twist (f := f)
      (Cocycle.IsTrivial.of_toFun_eq (fun a b => (hf a b).symm) hζ)
  · intro T _ hT
    exact realApproximation T hT.smooth hT.connectedSpace

end Langlands.GroupScheme
