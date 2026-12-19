import Langlands.Ngo.Counting.FiniteQuotientComparison
import Langlands.Ngo.Counting.LatticeComparisonProof

/-! # Comparison of normalized masses for finite type lattice quotients -/

open CategoryTheory AlgebraicGeometry

namespace Langlands.Ngo.Counting

universe u v

/-- Equality of normalized character masses in all sufficiently large degrees
implies equality in every positive degree, for represented finite type lattice
quotients and coefficients in any field of characteristic zero. -/
theorem finiteQuotientComparison : FiniteQuotientComparisonStatement.{u, v} := by
  intro k _ _ G G' _ _ _ _ X X' _ _ a a' ha hl ha' hl'
  exact degreeMassComparison.{u, v} k G G' X X' a a' ha hl ha' hl'

end Langlands.Ngo.Counting
