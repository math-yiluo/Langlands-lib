# The constant-term induction step of the decomposition of `L²([GL_n])` along cuspidal data

The module `Langlands.Automorphic.GeneralLinearCuspidalDatumConstantTermProof` works in the
namespace `Langlands.Automorphic.DiscreteHeckeIsolation`. It proves

`generalLinearCuspidalDatumConstantTerm : GeneralLinearCuspidalDatumConstantTermStatement`.

## Statement

The proposition is stated in the module
`Langlands.Automorphic.GeneralLinearCuspidalDatumConstantTermStatement`, whose page states it
precisely. Let `F` be a number field whose additive adele quotient is compact, `y` a vector of
canonical `L²([GL_{r+1}])`, and `cuspidalDatumShape d hd` an ordered block shape of `r + 1` with
`k` blocks of sizes `d j + 1`, with standard block parabolic `P`. Suppose that
`HasVanishingStandardBlockL2ConstantTerm F r y B'` holds for every ordered block shape `B'` of
`r + 1` whose cut set strictly contains that of the shape; these are the strict refinements, whose
block parabolics are the standard block parabolics strictly inside `P`. Suppose also that `y` is
orthogonal to the packet space `cuspidalDatumPacketSpace F r d hd S` of every family `S` of
cuspidal realizations of the blocks trivial on their positive split centres. Then
`HasVanishingStandardBlockL2ConstantTerm F r y (cuspidalDatumShape d hd)` holds: for every proper
rational parabolic of `GL_{r+1}` whose subgroup functor is the block parabolic of the shape, the
period of the representative of `y` over the rational quotient of its unipotent radical (the
constant term along it) vanishes for Haar-almost every point of the norm-one adelic group. For a
one-block shape the block parabolic is the whole group, which is not a proper parabolic, so this
quantification is empty and the conclusion holds trivially, as the statement page explains.

For the standard block parabolics of `GL_{r+1}`, this is the constant-term step underlying the
density argument in the proof of the Theorem of Mœglin–Waldspurger, *Spectral decomposition and
Eisenstein series*, II.1.12. In that argument, Remark 2 of I.3.4 gives the vanishing of a vector
orthogonal to all the pseudo-Eisenstein series. This is the completeness part of the
decomposition of `L²` along cuspidal data in Arthur, *Eisenstein series and the trace formula*,
Lemma 6. The orthogonality of the spaces attached to inequivalent cuspidal data, the other part of
that decomposition, is a separate result, treated in Mœglin–Waldspurger, II.2.1, and is not part
of this theorem.

## Proof

The proof is the term

`generalLinearCuspidalDatumConstantTerm_of_unfolding generalLinearCuspidalDatumPacketUnfolding
  generalLinearCuspidalDatumUnfoldedDetection`.

It combines three results of the Library.

- `generalLinearCuspidalDatumConstantTerm_of_unfolding`, in the module
  `Langlands.Automorphic.GeneralLinearCuspidalDatumConstantTermReduction`, proves the target from
  `GeneralLinearCuspidalDatumPacketUnfoldingStatement` and
  `GeneralLinearCuspidalDatumUnfoldedDetectionStatement`. The unfolding gives, for each packet
  `v` with section `φ` and profile `h₀`, a constant `c > 0`, the integrability of the unfolded
  integrand, and the identity `inner ℂ v y = c * I` with the unfolded integral `I`. The
  orthogonality hypothesis makes `inner ℂ v y` vanish, so `I = 0`. The detection statement then
  turns the vanishing of all unfolded integrals into the vanishing of the constant term along
  `P`.
- `generalLinearCuspidalDatumPacketUnfolding`, in the module
  `Langlands.Automorphic.GeneralLinearCuspidalDatumPacketUnfoldingProof`, proves
  `GeneralLinearCuspidalDatumPacketUnfoldingStatement`: the pseudo-Eisenstein packet of a
  cuspidal datum agrees with a continuous rational-invariant function whose `L²` class is `v`,
  and `inner ℂ v y` is a positive multiple, independent of `y`, of the integral of
  `conj(h₀(proj H(g)) φ(g)) · y_P(g)` over a fundamental domain of the norm-one rational points
  of `P`, where `y_P` is the constant term of `y` along `P`.
- `generalLinearCuspidalDatumUnfoldedDetection`, in the module
  `Langlands.Automorphic.GeneralLinearCuspidalDatumUnfoldedDetectionProof`, proves
  `GeneralLinearCuspidalDatumUnfoldedDetectionStatement`: if the constant terms along the
  standard block parabolics strictly inside `P` vanish and all unfolded pairings with packets of
  cuspidal data of the shape of `P` vanish, then the constant term along `P` vanishes almost
  everywhere.

The pages of these modules describe their proofs.
