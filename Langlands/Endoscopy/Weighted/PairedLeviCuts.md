# Transport of invariant Levi cuts

This module implements the identification of Levi root sets for the paired
splitting of C. Halleck-Dubé, *The weighted fundamental lemma for non-split
groups*, arXiv:2611.26750v1, §17, using the rational isogeny and its common
action.

`InvariantCut.rational_iff` characterizes the sets cut out by invariant
integral cocharacters using rational cocharacters. The perfect integral
pairing represents the cutting functional on the lattice. Invariance extends
to rational characters by clearing denominators. Conversely a nonzero
integral multiple of a rational cocharacter lies in the cocharacter lattice,
and this rescaling preserves both invariance and the zero roots.

Let $s$ be `PairedCut.index ψ` from the second set of signed roots to the
first. `PairedCut.cut_iff` says that $s^{-1}(R)$ is an invariant cut exactly
when $R$ is. The transpose rule translates evaluation into the first lattice,
where the two root values differ by the nonzero scalar of `PairedCut.scales`.
Equivariance of pullback transfers the fixedness equations in both directions.

`PairedCut.pair` uses $R$ and $s^{-1}(R)$ to give a `LeviPair`. The equalities
of sets of lines follow from the root scales and `push_coroot`. For every
preassigned pair, `PairedCut.second` proves that its second set is exactly
this preimage. Indeed, membership in a Levi is detected by membership of the
root line in its set of lines, since the defining linear form vanishes on a
whole line whenever it vanishes on a generator. Thus `pair_base` recovers the
original pair when the first Levi is an invariant cut.
