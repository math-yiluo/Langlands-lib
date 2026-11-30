import Langlands.GroupScheme.Rational.NumberFieldQuadraticAnisotropicToralKernelReduction
import Langlands.GroupScheme.Rational.QuadraticAnisotropicCorootRankOneSubgroupProof

/-! # The anisotropic quadratic toral kernel over number fields -/

universe u

namespace Langlands.GroupScheme

/-- A cocycle of an anisotropic maximal torus split by a quadratic Galois
extension is trivial in the simply connected ambient group if it is trivial
in the torus at every real place. -/
theorem numberFieldQuadraticAnisotropicToralKernel :
    NumberFieldQuadraticAnisotropicToralKernelStatement.{u} :=
  QuadraticAnisotropicToralKernel.numberFieldQuadraticAnisotropicToralKernel_of_rankOneSubgroup
    quadraticAnisotropicCorootRankOneSubgroup

end Langlands.GroupScheme
