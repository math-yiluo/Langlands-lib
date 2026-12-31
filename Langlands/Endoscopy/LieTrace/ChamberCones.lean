import Langlands.LinearAlgebra.GMFamilyChamberCoordinates

/-! # Polarized cones of a positive orthogonal set -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open GMFamily Classical
open scoped RealInnerProductSpace
universe u

namespace ChamberCones
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

/-- Projection of the chamber point to the relative space. -/
def point (Y : Finset E → a) (P : parabolics R a) : relativeSpace R a :=
  (relativeSpace R a).orthogonalProjectionOnto (Y P.val : E)

/-- The contribution at a displacement `x` from the argument to the vertex.
Walls are included on the positive side of the polarizing direction. -/
def term (hR : IsRootSet R) (ha : IsLeviSpace R a) (h : E)
    (P : parabolics R a) (x : relativeSpace R a) : ℝ :=
  ∏ i : simpleRoots a P.val,
    ((if 0 ≤ (chamberBasis hR ha P.property).equivFun x i then (1 : ℝ) else 0) -
      (if 0 < ⟪((i : a) : E), h⟫ then 0 else 1))

end ChamberCones
open ChamberCones

/-- The decomposition is pointwise, including on walls and for degenerate
positive orthogonal sets. -/
def ChamberConesStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} (hR : IsRootSet R) (ha : IsLeviSpace R a)
    {Y : Finset E → a}, IsPositiveOrthogonalSet R a Y →
    ∀ h : E, IsRegular R a h → ∀ z : relativeSpace R a,
      (convexHull ℝ (Set.range (point (R := R) Y))).indicator (1 : relativeSpace R a → ℝ) z =
        ∑ P : parabolics R a, term hR ha h P (point Y P - z)

end Langlands.Endoscopy.LieTrace
