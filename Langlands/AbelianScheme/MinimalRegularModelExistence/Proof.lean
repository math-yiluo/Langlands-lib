import Langlands.AbelianScheme.CurveModelResolutionProof
import Langlands.AbelianScheme.MinimalRegularModelExistence.MinimizationProof
import Langlands.AbelianScheme.MinimalRegularModelExistence.ProperFlatModel
import Langlands.AbelianScheme.MinimalRegularModelExistenceStatement

/-! # Existence of minimal regular models -/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AbelianScheme

/-- Every smooth proper geometrically connected curve over the fraction field of a
discrete valuation ring has a relatively minimal regular proper model
(Stacks Project, *Semistable Reduction*, Proposition 8.6, tag 0C2W). -/
theorem minimalRegularModelExistence : MinimalRegularModelExistenceStatement.{u} := by
  intro R K _ _ _ _ _ _ C c hc
  have : IsProper c := hc.2.1
  let model := Langlands.AlgebraicGeometry.ProperDvrModel.ofProper R c
  obtain ⟨Y, r, j, _, hY, _⟩ :=
    curveModelResolution R K C model.carrier c model.toBase model.genericInclusion
      hc model.proper model.flat model.genericPullback
  obtain ⟨Z, z, k, hZ, _⟩ :=
    minimalRegularModelOfRegularModel R K C Y c (r ≫ model.toBase) j hc hY
  exact ⟨Z, z, k, hZ⟩

end Langlands.AbelianScheme
