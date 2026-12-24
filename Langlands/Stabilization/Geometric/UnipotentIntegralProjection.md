# Projection on the rational unipotent classes at integral levels

This comparison concerns the outside condition on the sum (2.6) in
J. Arthur, *A stable trace formula I. General expansions*, §2, pp. 26–30,
and the unipotent indexing in *A measure on the unipotent variety*,
Theorem 8.1, p. 1269, with the number field extension on p. 1273.

Let $S$ contain every infinite place. In each component take levels
$K_v$ hyperspecial outside $S$, containing the integral levels from the
adelic identification at almost every place. Assume that for each finite
$v\notin S$ the set of tagged conjugacy classes at $v$ represented by
rational unipotent elements is finite. `UnipotentIntegralProjectionStatement`
draws the following conclusions.

* Every rational unipotent element has an adelic conjugate in the levels
  outside $S$. For a rational representative of a unipotent orbital
  index the full Jordan pair also meets these levels.
* For a central extension with the given kernel character and a
  unipotent index $e$, the indexing type of any `InvariantExpansion`
  at $e$ has at most one element. It has an element exactly when $e$
  is elliptic.
* Let $B$ be a finite indexing of **all** tagged rational unipotent
  labels at $S$ with orbital lifts $P$ whose unipotent factors realize
  this indexing. Assume that the invariant expansion projects to the
  indicated coefficient family and that on matching classes its rows
  come from the raw coefficients $a_b$ in the sense of `FromUnipotent`.
  This last condition compares the two orbital integrals up to a
  nonzero scalar and transforms the raw coefficient by the inverse
  scalar with the weight and stabilizer factor of (2.4). Then
  $$
    a_{\mathrm{ell}}(e)=\sum_{b\in B} a_b\,P.\mathrm{coord}(e,b).
  $$
  If $b$ represents $e$, this equals $a_b\,P.\mathrm{ratio}(b)$.

The statement derives the indexing and projection consequences. The
single-place finiteness and the measure and raw coefficient comparisons
remain hypotheses. No finiteness of classes without rational
representatives at the added places is needed.
