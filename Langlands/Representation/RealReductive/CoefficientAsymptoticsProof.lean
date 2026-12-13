import Langlands.Representation.RealReductive.ChamberCoefficientExpansion
import Langlands.Representation.RealReductive.ClosedChamberGrowth
import Langlands.Representation.RealReductive.CoefficientLpNecessity
import Langlands.Representation.RealReductive.CoefficientLpSufficiency
import Langlands.Representation.RealReductive.StandardFaceCoefficientExpansion

/-! # Chamber and face asymptotics of centre-finite, compact-bifinite functions -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- A common chamber expansion with its growth and integrability criteria
and the exact regroupings for all standard faces. -/
theorem coefficientAsymptotics : CoefficientAsymptoticsStatement.{u,v} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R hR P hP f hz hK
  obtain ⟨E, hE, hfin⟩ := P.exists_chamberCoefficientExpansion hP hR hz hK
  have hg := P.growthCriterion hP hR hz hK hE hfin
  refine ⟨E, hE, hfin, hg, ?_, fun Q h =>
    h.exists_standardFaceCoefficientExpansion hP hR hz hK hE hfin⟩
  intro hχ p hp _ _ μ hμ
  have hf : Continuous f := by
    let : NormedRing 𝔸 := moduleNormedRing 𝔸
    let : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
    let : ChartedSpace R.lieAlgebra G := R.expChartedSpace
    obtain ⟨V, d, w, hw, hs, hd, hc⟩ := hz
    exact hw ▸ (hs w).continuous
  exact ⟨CoefficientExpansion.strict_leadingExponents_of_memLp hR hP hf hz hK hE hfin hχ hp μ,
    CoefficientExpansion.memLp_of_strict_leadingExponents hR hP hf hfin hg
      (zero_lt_one.trans_le hp) μ hμ⟩

end Langlands.RealReductive
