# Range equality for segments with decreasing upper endpoints

`DiscreteSeriesDominanceOrderedRangeStatement` holds over both ℝ and ℂ. Suppose
the inducing blocks are irreducible admissible discrete series and
`DiscreteSeriesEndpointPairIrreducibilityFor` holds. A segment of length
\(k_i+1\) and center \(\mu_i\) has upper real endpoint
\(\operatorname{Re}(\mu_i)+k_i/2\). The segment indices order these endpoints
decreasingly, and the fine permutation \(u\) orders the real parts of the
individual exponents decreasingly. If \(H\) and \(D\) are regular normalized
values for \(wu\) on the reordered source and \(w\) on the original source,
respectively, where \(w\) reverses within each segment, their ranges agree
as spaces of functions on the full group.

The proof is by induction on the number of segments. With one segment the
exponents are strictly decreasing, so \(u=1\). Relabelling identifies the
sources and the cocycle with the identity permutation compares their values.
For the induction step, the leading-segment range comparison extracts the
first segment, which has a maximal upper endpoint. The leading split expresses
the residual operator as the first reversal together with a reordered tail
operator. The decreasing tail exponents and the inversions of the original
tail reversal give regular values on both tail sources. The induction
hypothesis compares their ranges. The leading and tail range lift applies
with the same value of the first reversal on both refinements.

The segment induction is from Mœglin and Waldspurger, *Le spectre résiduel
de GL(n)*, Annales scientifiques de l'École Normale Supérieure 22 (1989),
Lemma I.8(ii), printed p. 635 at (1)–(2). The leading-segment extraction
uses the argument for (2) on printed pp. 635–638.
