# Individual germ comparison from elliptic centralizer descent

`EllipticGermDescentStatement` works over a nonarchimedean local field
of characteristic zero. Use `RawOrbitalExpansion` for the ordinary
weighted germ \(g\) of the Levi \(M\) in \(X\), with centres \(D,U\),
lower integrals \(K\) and proper coefficients \(u\). Fix a filter
\(\ell\) on a family of inputs. This permits passage to a generating
family of distributions in the elliptic calculation.

For a finite sum with weights \(i_j\) and distributions \(r_j(x)\)
on the ambient invariant test quotient, `EllipticGermDescent` specifies
the following data.

* On the Levi representatives \(y\) among a finite set \(Y\) there are
  ordinary weighted centralizer slices \(W_y\). The distributions
  \(\delta_y(x)\) tend along \(\ell\) to their equisingular germ filters.
  The source distribution eventually equals the sum of their ordinary
  descents with coefficients \(c[y]\).
* Equality of split components on each such slice is equivalent to
  the same condition. Its failure forces the active parameter set
  to be empty. Inactive rows eventually vanish.
* When the split components agree, `Reduction` requires eventual
  `EllipticGermRows` data with stable descent and nonstandard comparison.
  On each Levi representative, the barred transfers applied to their
  unipotent distributions must factor through ordinary output descent.
  Their weighted sum **before** this descent must give the unipotent
  ordinary germ on the centralizer. The coefficient \(c[y]\) used
  after descent is the same as on the source side.

Assume also `WeightedGermSlice.Proper` for \(K,u\) at every Levi
representative. Then eventually along \(\ell\)
\[
 \sum_j i_j r_j(x)=g(\mathrm{src}(x)).
\]
The second assertion specializes this result to `AmbientTransfers` for
one elliptic datum \(e\) of \(M\). For the supplied family \(\delta\)
and stable-side maps \(h_j\), the left side is `endoscopicWeighted`
with the matrix centre index of \(e\). Its rows are the transfers of
\(h_j(\delta(x))\). The source is the transfer of \(\delta(x)\) to \(M\).

The origin is Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, III.8.1–4, pp. 409–421, especially III.8.4(1)–(2).
This gives a conditional comparison for the top germs in Arthur,
*A stable trace formula III*, §3, pp. 30–31, 34–35. The geometric
construction of the families, the equality of the two source and
ambient coefficients, and comparison on the smaller groups are inputs.
The result does not assert that a given elliptic datum admits such a
reduction or that the family generates the full germ filter.
