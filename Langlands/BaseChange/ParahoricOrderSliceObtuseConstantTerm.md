# The obtuse part of the order-slice constant term

Let \(B\) and \(C\) be compositions of \(n>0\). Consider the standard
parabolic with shape \(B\) and the parahoric order slice of shape \(C\) with
total determinant order \(v\). The test is normalized by the index of the
parahoric in the standard maximal compact subgroup.

`distribution_obtuse_constantTerm_parahoricOrderSlice` evaluates its
normalized constant term with the obtuse cutoff. It applies to a distribution
on the Levi whose composition with that cutoff is invariant under conjugation
by the intersection of the Levi with the maximal compact subgroup.

For each minimal double-coset representative \(w\), the formula sums over
nonnegative block orders \(d_i\) with total \(v\) that satisfy
`compactJacquetObtuseOrders`. The distribution is evaluated on the external
product of the index-normalized order slices of the restricted block shapes,
at the prescribed orders \(d_i\). The scalar on this product is
\(\sqrt{q^{\,\sum_i(n-n_i)d_i}}\), with \(q\) the residue cardinality and \(n_i\)
the Levi block sizes.

The proof uses the block membership and subgroup calculations to identify
the pulled-back slice and absorb its chain indices into the individual tests.
Integral entries force nonnegative determinant order on each block. At a
point with the prescribed total order in the obtuse chamber, precisely one
tuple in the finite sum matches its block determinant orders. All summands
vanish outside the pulled-back slice or the obtuse chamber. Applying the
distribution to this test-function identity yields the stated formula.

The formula combines the compact average and the order weight of Lemma IV.4
with the determinant-order cutoff used in Lemma V.12 of J.-L. Waldspurger,
*Sur les intégrales orbitales tordues pour les groupes linéaires: un
lemme fondamental*, Canadian Journal of Mathematics 43 (4) (1991),
852–896, pp. 865–866 and 878–881.
