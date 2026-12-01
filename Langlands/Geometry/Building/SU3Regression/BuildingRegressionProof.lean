import Langlands.Geometry.Building.SU3Regression.DepthZeroProof

/-!
# The quasi-split `SU_3`: proof of the building regression statement

`su3BuildingRegression` proves `SU3BuildingRegressionStatement`, the conjunction of the
relative-root, affine-root, reduced-building and depth-zero statements for KP building data of
the quasi-split `SU_3`, from their proofs `su3RelativeRoots`, `su3AffineRoots`,
`su3ReducedBuilding` and `su3DepthZeroQuotients`.
-/

universe u

namespace Langlands.Geometry.Building

/-- **The `SU_3` building regression** (KP §2.7, Corollary 3.2.6, §3.2(f), Theorem 9.9.3). -/
theorem su3BuildingRegression : SU3BuildingRegressionStatement.{u} :=
  ⟨su3RelativeRoots, su3AffineRoots, su3ReducedBuilding, su3DepthZeroQuotients⟩

end Langlands.Geometry.Building
