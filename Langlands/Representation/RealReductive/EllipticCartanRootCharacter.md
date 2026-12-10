# Root characters of elliptic Cartan subgroups

The polar decomposition of a Cartan subgroup in the zero group has
compact factor `cartanCompactPart` and vector factor `cartanSplitSubspace`.
For an elliptic Cartan the split subspace of the Cartan Lie algebra is
the split centre. Its intersection with the Lie algebra of the zero
group vanishes, so the Cartan subgroup in the zero group is compact.
The continuous root character has modulus one because the norms of its
values on all powers of a Cartan element are bounded. Applying the same
argument to the inverse gives the reverse inequality.

For connected real points, the root character on a Cartan exponential
has value \(\exp(\alpha(Y))\) by `cartanRootCharacter_cartanZeroExp`.
Its modulus is \(\exp(\operatorname{Re}\alpha(Y))=1\), so the real part
of the root vanishes on the zero Cartan. The split centre is killed by
every root, which extends this equality to the full Cartan Lie algebra.
The scalar action of a Cartan element on a root line is its determinant
by `finrank_cartanRootSpace_eq_one`.

For a root with \(\operatorname{Im}\alpha(H_\alpha)\ne 0\),
`cartanRootPhase` assigns to \(b\) the vector
\[
\frac{\arg \xi_\alpha(b)}{\operatorname{Im}\alpha(H_\alpha)}H_\alpha
\quad\text{in the zero Cartan}.
\]
The root character of this vector's exponential equals \(\xi_\alpha(b)\).
The formula uses the coroot normalization from `HarishChandraParameter`
and the inclusion of that coroot in the zero Cartan from
`CartanCorootZeroLieAlgebra`.
