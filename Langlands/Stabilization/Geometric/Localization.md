# Detection of geometric coefficients and stability

`Langlands.Stabilization.Geometric.LocalizationStatement` gives the
localization step in James Arthur, *A stable trace formula I. General
expansions*, §7, Lemma 7.2, pp. 95–97. It applies to differences of
expansions as well as to a single form. The support convention comes from
§1, pp. 15–17, and the two bases from §5, p. 75.

* A distribution in `D.U p` vanishes on a test whose support misses the
  locus of `p`.
* Suppose the nonzero members of a family `d` meet any bounded set in
  only finitely many parts (`D.FiniteOnSupports d`). On every fixed test
  there are finitely many nonzero evaluations. In any basis on each part,
  there are also only finitely many nonzero individual summands, and their
  sum is the sum of the evaluations. This applies to both bases without a
  finite dimension assumption.
* Under `ζ.WeylConstant V`, admissibility of an invariant or extended
  endoscopic index is equivalent to admissibility of the entire locus of
  its part.
* Assume in addition the local variation hypothesis for the range under
  consideration and `D.FiniteOnSupports d`. Vanishing of the sum on the
  tests in that range is equivalent to vanishing of every distribution on
  an allowed part. If the stable basis vectors span the stable subspace in
  each part (`D.StableSpan`), vanishing on stably null tests in the range
  is equivalent to vanishing of every coordinate outside `D.Δ` on the
  allowed parts.

The allowed parts are all parts in the orbital range and the admissible
ones in the elliptic range. The local hypotheses are those of
`GeometricLocalization`. The local finiteness of the particular families
in the trace formula requires separate input about their supports.
