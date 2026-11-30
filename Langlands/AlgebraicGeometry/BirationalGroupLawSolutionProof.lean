import Langlands.AlgebraicGeometry.BirationalGroupLawSolutionStatement
import Langlands.AlgebraicGeometry.StrictBirationalGroupLawRestrictionProof
import Langlands.AlgebraicGeometry.StrictBirationalGroupLawHenselianSolutionProof
import Langlands.AlgebraicGeometry.StrictBirationalGroupLawSolutionDescentProof
import Langlands.AlgebraicGeometry.BirationalGroupLawGenericGroupSolutionProof

/-! # Solutions of birational group laws over a discrete valuation ring -/

universe u

namespace Langlands.AlgebraicGeometry

/-- A birational group law on a smooth, separated, faithfully flat scheme of finite type
over a discrete valuation ring has a solution. If the generic law is a group law, the
solution can be taken with domain all of `X`. -/
theorem birationalGroupLawSolution : BirationalGroupLawSolutionStatement.{u} := by
  intro R _ _ _ X f hSmooth hSep hFinite hCompact hSurj m
  obtain ⟨X', hDense, hStrict⟩ :=
    strictBirationalGroupLawRestriction R X f hSmooth hSep hFinite hCompact hSurj m
  obtain ⟨σ, -⟩ :=
    strictBirationalGroupLawSolutionDescent strictBirationalGroupLawHenselianSolution
      R X f hSmooth hSep hFinite hCompact hSurj m X' hDense hStrict
  exact ⟨⟨σ⟩, fun hGeneric =>
    birationalGroupLawGenericGroupSolution R X f hSmooth hSep hFinite hCompact hSurj m hGeneric ⟨σ⟩⟩

end Langlands.AlgebraicGeometry
