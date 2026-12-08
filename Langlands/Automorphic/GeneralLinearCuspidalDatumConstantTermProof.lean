import Langlands.Automorphic.GeneralLinearCuspidalDatumConstantTermReduction
import Langlands.Automorphic.GeneralLinearCuspidalDatumPacketUnfoldingProof
import Langlands.Automorphic.GeneralLinearCuspidalDatumUnfoldedDetectionProof

/-! # The constant-term induction step of the decomposition of `L²([GL_n])` along cuspidal data

This module proves `GeneralLinearCuspidalDatumConstantTermStatement` (Mœglin–Waldspurger,
*Spectral decomposition and Eisenstein series*, II.1.12; Arthur, Lemma 6). It applies the
reduction `generalLinearCuspidalDatumConstantTerm_of_unfolding` to the unfolding of the
pseudo-Eisenstein packets, `generalLinearCuspidalDatumPacketUnfolding`, and to the detection of
the constant term by the unfolded pairings, `generalLinearCuspidalDatumUnfoldedDetection`. -/

set_option autoImplicit false

namespace Langlands.Automorphic.DiscreteHeckeIsolation

/-- **The constant-term induction step along cuspidal data.** If the constant terms of a
canonical `L²([GL_{r+1}])` vector along the standard block parabolics strictly inside the block
parabolic of a block shape vanish, and the vector is orthogonal to the pseudo-Eisenstein packets
of every cuspidal datum of that shape trivial on the positive split centres, then its constant
term along the block parabolic of the shape vanishes. -/
theorem generalLinearCuspidalDatumConstantTerm :
    GeneralLinearCuspidalDatumConstantTermStatement :=
  generalLinearCuspidalDatumConstantTerm_of_unfolding generalLinearCuspidalDatumPacketUnfolding
    generalLinearCuspidalDatumUnfoldedDetection

end Langlands.Automorphic.DiscreteHeckeIsolation
