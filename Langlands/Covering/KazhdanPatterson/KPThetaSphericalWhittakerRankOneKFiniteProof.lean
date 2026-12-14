import Langlands.Covering.KazhdanPatterson.KPThetaSphericalWhittakerRankOneKFiniteReduction
import Langlands.Covering.KazhdanPatterson.KPThetaSphericalWhittakerRankOneKFiniteSmallDegreeProof
import Langlands.Covering.KazhdanPatterson.KPThetaWhittakerInfiniteFactorProof
import Langlands.Covering.KazhdanPatterson.KPThetaFixedInfiniteFactorImageReduction
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalKernelKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPEisensteinContinuationKFiniteProof

/-! # Spherical Whittaker rank one on compact-finite vectors -/

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField

universe u

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
/-- Spherical rank one given the single tensor image for fixed infinite factors. -/
theorem kpThetaSphericalWhittakerRankOneKFinite_of_fixedInfiniteFactorImage
    (himg : KPThetaFixedInfiniteFactorImageStatement.{u}) :
    KPThetaSphericalWhittakerRankOneKFiniteStatement.{u} := by
  intro K _ _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  by_cases hn : n ≤ 2
  · exact kpThetaSphericalWhittakerRankOneKFiniteSmallDegree K n hn hζ r c hc ρ J hJ s hs
      hcoeff hTor hOpen hπ ε hε
  have : IsTotallyComplex K := nrRealPlaces_eq_zero_iff.mp
    (InfinitePlace.IsPrimitiveRoot.nrRealPlaces_eq_zero_of_two_lt (lt_of_not_ge hn)
      ((mem_primitiveRoots (NeZero.pos n)).mp hζ.choose_spec))
  exact kpThetaSphericalWhittakerRankOneKFiniteProperties_of_infiniteFactor
    hζ c hc ρ hJ s hs hOpen hπ _ _ ε hε hcoeff
    (kpExceptionalUniformBounds K n hζ (r + 1) c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (kpThetaWhittakerInfiniteFactor K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (himg K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)

/-- The spherical Whittaker coefficients on compact-finite vectors share a
single linear form on the finite tensor product. -/
theorem kpThetaSphericalWhittakerRankOneKFinite :
    KPThetaSphericalWhittakerRankOneKFiniteStatement.{u} :=
  kpThetaSphericalWhittakerRankOneKFinite_of_fixedInfiniteFactorImage
    (kpThetaFixedInfiniteFactorImage_of_inputs kpExceptionalGlobalKernelKFinite
      kpEisensteinContinuationKFinite)

end Langlands.KazhdanPatterson
