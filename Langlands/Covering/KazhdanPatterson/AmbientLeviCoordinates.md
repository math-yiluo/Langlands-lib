# Block coordinates on the ambient Levi cover

Let \(\sigma\) be a two-cocycle on \(\mathrm{GL}_r(F)\) with values
in an abelian group \(A\), let \(H\colon F^\times\times F^\times\to A\)
be bimultiplicative and let \(c\) be an integer. The two cocycles of
this file are defined with no further hypothesis. Restricting
\(\sigma\) to a standard block and removing the determinant twist of
exponent \(c\) gives `ambientUntwistedBlockCocycle`. Multiplying the
resulting block cocycles and the determinant pairing in their standard
order gives `ambientLeviCocycle`.

The comparison with the ambient Levi preimage is conditional. Its
hypotheses are:

- the Kazhdan–Patterson diagonal formula: on diagonal matrices
  \(\sigma\) equals `torusPairing H c`, the product of
  \(H(t_i,u_j)\) over \(i<j\) times \(H(\det t,\det u)^c\);
- skew-symmetry of the symbol, \(H(b,a)=H(a,b)^{-1}\);
- a natural number \(e\) with \(a^e=1\) for every \(a\in A\) whose
  image in \(F\) is nonzero.

Under these hypotheses the block cocycle and the ambient restriction
have the same within-block values, by cancellation of the two
determinant twists, and their ratios on distinct blocks agree by the
ambient cross-block commutator formula `ambientCrossBlockRatio`, which
uses all three hypotheses. These identities give the comparison cochain
`ambientLeviMapData` and the extension equivalence
`ambientLeviCoverEquiv` onto the full ambient preimage of the Levi.
The equivalence preserves the central coefficients and the chosen
section on each individual block.

The diagonal formula alone does not give the comparison. Take
\(F=\mathbb F_2\), \(A=\{\pm1\}\), \(H=1\), \(c=0\), and pull back
\(\mathrm{Pin}^+(15)\to\mathrm O(15)\) along the permutation action
of \(\mathrm{GL}_4(\mathbb F_2)\) on the fifteen nonzero vectors. The
diagonal subgroup is trivial, so a normalized section satisfies the
diagonal formula. For the blocks of sizes \(2,2\), the transvections
\(1+E_{12}\) and \(1+E_{34}\) each act by four disjoint
transpositions and their product by six. A lift of a product of \(k\)
disjoint transpositions squares to \((-1)^{k(k-1)/2}\), so the two
lifts square to \(+1\) and a lift of the product squares to \(-1\).
The two lifts therefore do not commute, whereas lifts from distinct
blocks commute in the block cocycle with \(H=1\). Here every exponent
killing \(A\) is even and vanishes in \(F\).

The block expression is from Banks, Levy, and Sepanski,
*Block-compatible metaplectic cocycles*, §3, Theorem 11,
printed pp. 156–158 (PDF pp. 26–28). Here the internal cocycles
are defined by ambient restriction. Identifying them with the
independent lower-rank normalized cocycles uses the restriction
identity of Corollary 9, printed p. 154 (PDF p. 24).
[DOI 10.1515/crll.1999.507.131](https://doi.org/10.1515/crll.1999.507.131)
