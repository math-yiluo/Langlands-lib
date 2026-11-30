import Langlands.Representation.CuspidalSupport.RationalCuspidalInertiaFinitenessReduction
import Langlands.Representation.CuspidalSupport.RationalNormKernelFixedLevelFinitenessProof
import Langlands.Representation.CuspidalSupport.RationalNormKernelTwistEquivalenceProof
import Langlands.BruhatTits.SpecialCompact.JointBasisProof

/-! # Renard VI.3.4, concluding remark: finiteness of cuspidal inertia classes

For every compact open subgroup `K` of the actual rational-point group, only
finitely many actual unramified inertia classes have an irreducible
proper-standard-cuspidal representative with a nonzero `K`-fixed vector.

The proof applies the reduction `rationalCuspidalInertiaFiniteness_of_jointBasis`
to three theorems: condition (KF) on the common rational-character norm kernel
(`rationalNormKernelFixedLevelFiniteness`), the norm-kernel twist equivalence of
VI.3.2(iii) (`rationalNormKernelTwistEquivalence`) and the joint special-compact
basis of V.5.1–V.5.2 (`BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence`).
-/

namespace Langlands.CuspidalSupport

universe uF uV

/-- Renard VI.3.4, concluding remark, on the actual rational-point group: for
every compact open subgroup `K`, the actual unramified inertia classes having an
irreducible proper-standard-cuspidal representative with a nonzero `K`-fixed
vector form a finite set. The field universe `uF` and the carrier universe `uV`
are independent. -/
theorem rationalCuspidalInertiaFiniteness :
    RationalCuspidalInertiaFinitenessStatement.{uF, uV} :=
  rationalCuspidalInertiaFiniteness_of_jointBasis
    rationalNormKernelFixedLevelFiniteness.{uF, uV}
    rationalNormKernelTwistEquivalence.{uF, uV, uV}
    BruhatTits.SpecialCompact.jointSpecialCompactBasisExistence.{uF}

end Langlands.CuspidalSupport
