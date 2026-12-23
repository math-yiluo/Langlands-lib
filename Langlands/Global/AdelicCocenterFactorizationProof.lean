import Langlands.Global.AdelicCocenterFactorizationReduction
import Langlands.Global.FiniteCocenterSurjectivityProof
import Langlands.Global.TorusInfiniteDensityProof

/-! # The adelic factorization of the cocenter -/

namespace Langlands.Global

/-- For a connected reductive group `G` over a number field with simply connected derived
subgroup, every adelic point of the cocenter `C = G / G_der` is a rational point of `C` times
the image of an adelic point of `G`. -/
theorem adelicCocenterFactorization : AdelicCocenterFactorizationStatement :=
  AdelicGroupPoints.adelicCocenterFactorization_of_finite_of_infinite
    finiteCocenterSurjectivity torusInfiniteDensity

end Langlands.Global
