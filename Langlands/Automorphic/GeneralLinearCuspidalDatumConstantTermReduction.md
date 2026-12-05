# The constant-term induction step from unfolding and detection

The module `Langlands.Automorphic.GeneralLinearCuspidalDatumConstantTermReduction` works in the
namespace `Langlands.Automorphic.DiscreteHeckeIsolation`. Its theorem

`generalLinearCuspidalDatumConstantTerm_of_unfolding
  (hU : GeneralLinearCuspidalDatumPacketUnfoldingStatement)
  (hD : GeneralLinearCuspidalDatumUnfoldedDetectionStatement) :
  GeneralLinearCuspidalDatumConstantTermStatement`

proves the induction step of the decomposition of `L²([GL_n])` along cuspidal data
(module `Langlands.Automorphic.GeneralLinearCuspidalDatumConstantTermStatement`) from two
propositions:

- the unfolding of the pseudo-Eisenstein packets of a cuspidal datum against `L²`
  (module `Langlands.Automorphic.GeneralLinearCuspidalDatumPacketUnfoldingStatement`), and
- the detection of the constant term along the standard block parabolic by the unfolded pairings
  (module `Langlands.Automorphic.GeneralLinearCuspidalDatumUnfoldedDetectionStatement`).

It does not prove these two propositions. This is the decomposition of the proof of
Mœglin–Waldspurger, *Spectral decomposition and Eisenstein series*, II.1.12, into the unfolding
of the scalar product and the vanishing of the cuspidal part of the constant term.

## Proof

Fix `F`, `r`, the vector `y`, the block data `d`, `hd`, and the hypotheses of
`GeneralLinearCuspidalDatumConstantTermStatement`: vanishing constant terms along the strict
refinements (`hRefine`) and orthogonality to the packet spaces of the data trivial on the
positive split centres (`hOrth`). Let `P` be a proper rational parabolic whose subgroup functor is
the block parabolic of `cuspidalDatumShape d hd`. The proof applies `hD` to `y`, `hRefine` and
`P`. It remains to check the second hypothesis of `hD`.

Let `S` be a family of block realizations trivial on the positive split centres, `φ` a section
of the datum and `h₀` a smooth compactly supported profile. `hU` gives a continuous
rational-invariant function `f` equal to the packet `cuspidalDatumPacket d hd φ h₀`, its `L²`
class `v`, and a constant `c > 0`. For `P` and `y`, it also gives the integrability of the
unfolded integrand and the identity `inner ℂ v y = c * I`, where `I` is the unfolded integral.
The integrability is the first half of the hypothesis of `hD`.

The data `φ`, `h₀`, `f` witness that `v` lies in the generating set of
`cuspidalDatumPacketSpace F r d hd S`. Hence `v` lies in its span (`Submodule.subset_span`) and in
the closure of the span (`Submodule.le_topologicalClosure`). Then `hOrth` gives
`inner ℂ v y = 0`, so `c * I = 0`. Since `c` is a nonzero real number, `(c : ℂ) ≠ 0`
(`Complex.ofReal_ne_zero`), and `mul_eq_zero` gives `I = 0`.
