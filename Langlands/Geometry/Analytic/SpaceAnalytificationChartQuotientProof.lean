import Langlands.AlgebraicGeometry.AlgebraicSpace.SeparatedElementaryEtalePointProof
import Langlands.Geometry.Analytic.EtaleHomSheafProof
import Langlands.Geometry.Analytic.SpaceAnalytificationChartQuotientReduction

/-!
# Analytic quotients of étale affine chart families: proof

The chart form of Conrad–Temkin, Theorem 4.2.2: a family of étale affine charts of a
separated algebraic space over a complete ultrametric nontrivially normed field has an
analytic quotient. The proof applies the reduction
`ChartQuotient.spaceAnalytificationChartQuotient_of` to the elementary étale point theorem
`separatedElementaryEtalePoint` and to the étale Hom-sheaf theorem `etaleHomSheaf`.
-/

universe u

namespace Langlands.Analytic.SpaceAnalytification

/-- **Conrad–Temkin 4.2.2, chart form.** For every family of étale affine test points
`xᵢ : Spec Aᵢ → X` of a separated algebraic space `X` over `Spec K`, there are an analytic
space `Y` and étale, jointly surjective maps `πᵢ : Spec(Aᵢ)ᵃⁿ → Y` carrying every presheaf
fibre square `Spec B = Spec Aᵢ ×_X Spec Aⱼ` of affine test points to a pullback square. -/
theorem spaceAnalytificationChartQuotient : SpaceAnalytificationChartQuotientStatement.{u} :=
  ChartQuotient.spaceAnalytificationChartQuotient_of.{u}
    Langlands.AlgebraicGeometry.AlgebraicSpace.separatedElementaryEtalePoint.{u}
    SaturatedAtlasPresentation.etaleHomSheaf.{u, u}

end Langlands.Analytic.SpaceAnalytification
