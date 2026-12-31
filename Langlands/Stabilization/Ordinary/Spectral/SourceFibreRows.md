# Rational orbits in a regular stable class at one free height

In Arthur, *A stable trace formula III*, §5, pp. 72–73, condition (iv) imposes a local stable kernel in the comparison for Corollary 5.2(b). Here that kernel is expressed on a spectral window by finite sums of ordinary orbital evaluations, in the form used by `MinimalProducts.nullPiece`.

`SourceFibreIndex` restricts the regular points indexing stable classes to a chosen free height $a$. It allows different points indexing the same class. For such a point $p$, `sourceFibreRow` evaluates the ordinary orbital row at one rational representative from the finite transversal supplied by `StableSource`.

For any source evaluation system, `sourceEval_freeCut` shows that cutting a test to $a$ retains the evaluation exactly at points of free height $a$ and kills it elsewhere. The evaluation uses the slice at the height of the regular point, and that height determines the free height via the ordinary logarithm and two quotient maps. The stable class parameter is constant on each stable class, so all representatives have the same height. Thus `sourceFibreRow_freeCut` retains each individual evaluation.

`sourceFibreRow_sum` expands the stable row using the sum of unit coefficients over the transversal. The common height permits evaluation on the same slice for all terms. For `nullPiece_sourceWindow`, a test in the window is fixed by the height cut. Hence all stable evaluations at the other free heights vanish. The sums at the selected height therefore suffice to impose `sourceStableNull` on the window. The argument uses local orbital data and does not assert a factorization of global stable classes.
