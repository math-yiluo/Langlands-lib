import Langlands.Automorphic.GeneralLinearCuspidalDatumDetectionReduction
import Langlands.Automorphic.GeneralLinearStandardBlockL2CuspidalityProof
import Langlands.Automorphic.GeneralLinearCuspidalDatumConstantTermProof

/-! # Cuspidal data detect the noncuspidal spectrum of `GL_n`

This module proves `GeneralLinearCuspidalDatumDetectionStatement`, a consequence of the
decomposition of `L²([GL_n])` along cuspidal data (Langlands; Arthur, *Eisenstein series and the
trace formula*, Lemma 6): a canonical `L²([GL_{r+1}])` vector orthogonal to the
pseudo-Eisenstein packets of every cuspidal datum with at least two blocks, trivial on the
positive split centres of the blocks, is cuspidal.

It applies the reduction `generalLinearCuspidalDatumDetection_of_constantTerm` to two results:
`generalLinearStandardBlockL2Cuspidality`, which says that the vanishing of the constant terms
along the standard block parabolics implies cuspidality, and
`generalLinearCuspidalDatumConstantTerm`, the constant-term induction step along cuspidal data. -/

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

/-- **Cuspidal data detect the noncuspidal spectrum of `GL_n`.** A vector of canonical
`L²([GL_{r+1}])` orthogonal to the packet spaces of all cuspidal data with at least two blocks,
each block trivial on its positive split centre, lies in the cuspidal subspace. -/
theorem generalLinearCuspidalDatumDetection : GeneralLinearCuspidalDatumDetectionStatement :=
  generalLinearCuspidalDatumDetection_of_constantTerm generalLinearStandardBlockL2Cuspidality
    generalLinearCuspidalDatumConstantTerm

example : GeneralLinearCuspidalDatumDetectionStatement := generalLinearCuspidalDatumDetection

end Langlands.Automorphic.DiscreteHeckeIsolation
