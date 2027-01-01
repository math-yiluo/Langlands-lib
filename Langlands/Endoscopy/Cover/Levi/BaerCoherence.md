# Unit, interchange and reassociation of the disjoint union comparison

`Langlands.Endoscopy.Cover.BaerCoherenceStatement` gives coherence laws
for the quotient at the end of T. Kaletha, *On L-embeddings and double
covers of tori over local fields*, Amer. J. Math. 148 (2026), Remark 6.4.6,
p. 1285. These laws are consequences of Definition 3.1.1 and Remark 3.1.3,
pp. 1237–1238, with reindexing as in Example 5.1.3 p. 1259. Source
`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`.

The field, torus, finite Galois extension, cover data and
`IsDoubleCover` inputs are as in `BaerDecompositionStatement`. The
statement compares the `merge` maps of given `BaerComparison` objects.
It uses their specified tuple formulas. Existence for a given signed
partition is the separate content of `BaerDecompositionStatement`. Each
cover input can be supplied by `doubleCover` in characteristic zero over
a common splitting field. These comparisons also apply in other
characteristics when the same cover properties hold.

* Interchange precomposes the index equivalence with the swap. It gives a
  signed partition, and merging the swapped pair gives the same point of
  the union cover.
* For an empty first summand, `IsEmptyComparison` identifies its cover with
  $\mu_2(\mathbb C)\times T(F)$ by a multiplicative homeomorphism $w$
  carrying each signed tuple to its class. `IsTupleReindex` gives a
  multiplicative homeomorphism $g$ from the second cover to the union
  cover preserving the base and sign and carrying every coordinate to its
  corresponding index. The asserted equation is
  $m(w(z,p_B(y)),y)=i_D(z)g(y)$. For an empty second summand the equation
  is $m(x,w(z,p_A(x)))=i_D(z)g(x)$. At $z=1$ these are the unit laws.
  Both assertions include the case of two empty summands.
* For three entries $x,y,z$ above the same point, the two intermediate
  index sets may differ. Assume only that the two routes embed each of
  the three sets of indices identically into the final set. The equation
  in the final cover is
  $$m_{(AB)C}(m_{AB}(x,y),z)=m_{A(BC)}(x,m_{BC}(y,z)).$$
  The lemmas `merge_fst` and `merge_snd` verify the common-base conditions
  using the projection of the Baer sum. This equality on triples fixes the
  comparison on all representatives, with their signs, for the two
  parenthesizations.

The reason for these laws is that each index retains its tuple coordinate
and the free signs multiply in the abelian sign group. No choice of
ordering of orbit representatives or injectivity of the label map is
needed.
