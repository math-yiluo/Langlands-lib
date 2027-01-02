# Proof of the rational standard Levi construction

`Langlands.Endoscopy.MW.pinnedLevi` proves `PinnedLeviStatement`.

`PinnedLevi.polarize` adapts the integral polarization argument of
`Endoscopy.Weighted.DiagramDominantLeviProof`. It takes
$\nu=\sum_i\langle x,\alpha_i^\vee\rangle\,\alpha_i^\vee$, summing
over all absolute roots. Symmetry of the root form and its pairing
identity give

$$
  2\langle\alpha_i,\nu\rangle
  = (\alpha_i,\alpha_i)\langle x,\alpha_i^\vee\rangle.
$$

The root lengths are positive, giving dominance and equality of the
vanishing sets. Reindexing the sum defining the polarization shows that
every root datum automorphism fixing $x$ also fixes $\nu$ on the coweight
side. Applying this to the star action gives the required Galois
invariance. When $x$ is central in the dual, every coefficient in
the sum vanishes, so $\nu=0$ and the face contains every root.

`Weighted.diagramStandardLevi` now supplies the rational cocharacter and its
centralizer with torus, root and chamber comparisons. Both the ambient group
and the centralizer are quasi-split by `Weighted.quasiSplit_of_rationalChamber`.
`PinnedLevi.pair` factors this particular inclusion $j$ through the
dynamic parabolic $i:P\to G$ of the same cocharacter. Its dynamic
unipotent subgroup is the geometric unipotent radical of $P$. The
dynamic decomposition therefore makes the factor $l:M\to P$ a rational
Levi inclusion with $i\circ l=j$. The identity automorphisms of $P$
and $M$ and the unit section of $G$ give the origin of the Levi space.

Finally `PinnedLevi.repin` applies
`QuasiSplitPinnedRealization.exists_compatibleVectors` to the Levi's stable
base. `EndoscopicDescent.rational_of_vectors` gives rationality of the
splitting. Replacing the vectors preserves the face data, including the
inclusion and defining cocharacter.
