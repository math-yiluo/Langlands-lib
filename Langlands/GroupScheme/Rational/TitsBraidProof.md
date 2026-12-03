# Braid relations for the pinned Tits lifts

`Langlands.GroupScheme.titsBraid` proves
`Langlands.GroupScheme.TitsBraidStatement.{u}`. For a split pinning over any field,
the product of the Weyl classes of two pinned simple lifts has positive order
\(m\), and the two alternating products of \(m\) lifts agree in the rational
normalizer. The theorem includes equal simple roots.

## Order in the relative Weyl group

`IsSplitTorus.relativeWeylCharacterAction_injective` identifies the order in
\(N_G(T)(k)/C_G(T)(k)\) with the order of the induced automorphism of \(X^*(T)\).
By `SplitPinning.weylAction_titsNormalizerPoint`, the automorphism induced by
the product is \(s_a s_b\). For \(a=b\), the reflection squares to the identity,
so \(m=1\) and the two words agree.

Conjugating by the weight-lattice map of a root datum equivalence preserves
the order. In coordinates, for distinct simple roots \(c,j\), the proof
computes powers of \(s_c s_j\) on an arbitrary character \(x\) by writing
\((s_c s_j)^n x = x + r_n c + t_n j\). With
\(A=\langle c,j^\vee\rangle\), \(B=\langle j,c^\vee\rangle\),
\(X=\langle x,c^\vee\rangle\) and \(Y=\langle x,j^\vee\rangle\), the recurrence
starts at \((0,0)\) and has steps

\[
t_{n+1}=-t_n-Y-Ar_n,\qquad
r_{n+1}=-r_n-X-Bt_{n+1}.
\]

The steps apply \(s_j\) followed by \(s_c\). For each pair of Cartan integers
in `simple_pair_cases`, the recurrence gives zero coefficients at
`braidLength (A * B)`, which is \(2,3,4\) or \(6\). At every smaller positive
exponent, evaluating on \(c\) and pairing with \(c^\vee\) distinguishes the
power from the identity. This proves that the braid length is the exact order
on the full lattice.

## Equality of the pinned products

Choose split-torus coordinates and use `localSplitFibrewiseRootDatumExistence`
to obtain the coordinate root datum. Specializing its field data along the
identity base change gives a root datum for the coordinate torus inclusion.
`exists_rootDatumEquiv_of_torusCompatibleIso` then identifies it with the
pinning's root datum and transports the base. The subgroup and equivariance
conditions for each normalized positive simple-root map transport along the
torus isomorphism.

`exists_unit_weylNormalization` supplies the scalings of the negative
simple-root maps for which the associated rank-one point acts by the simple
reflection. Together with the descending words and `localSplitRankOneNormal`,
these give `LocalSplitCell.IsNormalSimpleData`. The two outer factors of the
rank-one point lie in the opposite root group and give a normalizing product
around the pinned point of coordinate one. The uniqueness theorem
`SplitPinning.NormalizedRootParametrization.eq_oppositeFactorPair` identifies
this point with `p.titsNormalizerPoint` for the corresponding simple root.

The point identity `LocalSplitCell.wordBase_braids_of_partnerUnique` now
applies using `localSplitRootPartnerUniqueness`. It gives equality of the two
alternating products in \(G(k)\) at the computed order. Mathlib's
`CoxeterSystem.alternatingWord a b m` ends in \(b\), so its first letter is
\(a\) for even \(m\) and \(b\) for odd \(m\). This parity comparison identifies
the two words with the ones in the point identity. Injectivity of the subgroup
inclusion gives equality in \(N_G(T)(k)\).

## Source

Jacques Tits, *Normalisateurs de tores I. Groupes de Coxeter étendus*,
Journal of Algebra 4 (1966), pp. 96–116, registered as
`tits-1966-normalisateurs-de-tores-i` with SHA-256
`8b05f6f9017c869388181f16c5598f2094d511ea9e46173c2a7b6f68fa6de96f`.
The alternating product convention is in §0.1 (printed p. 98). The braid
condition for normalizer lifts is in §§3.1–3.2 (printed pp. 107–108), and
the normalizer and its rank-one subgroups are in §4.2 (printed pp. 112–113).
Theorem 4.4 (printed p. 114) places the Chevalley normalizer in the class
satisfying the braid condition. The same relation appears among the extended
Weyl group relations in §4.6(3) (printed p. 115).

Tits proves Theorem 4.4 by reduction to the simply connected root datum and
application of Theorem 3.3 (printed p. 108). The Lean proof uses the rank-two
point calculations documented in
[LocalSplitWeylBraid](../Reductive/LocalSplitWeylBraid.md) and
[LocalSplitWeylChains](../Reductive/LocalSplitWeylChains.md), together with
transport from the given pinning.
