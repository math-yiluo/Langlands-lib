# Rational parabolics for split odd special orthogonal groups

For a finite extension $K$ of $\mathbf Q_p$, `SplitBC.OddOrthogonal.rationalParabolics K n`
realizes the system `parabolics K n` on the determinant-one matrix group of
rank $n$. The parabolics are images of rational parabolics on points. Each
maximal proper member is equipped with the Levi and rational data from a
conjugate of an isotropic subspace stabilizer. This is the connected odd
orthogonal input for AGIKMS, Appendix C.1 (pp. 165–167), using the matrix
coordinates of §§1.1–1.2 and Appendix A.3. There is no restriction on $p$.

`standardFlags` indexes the single cuts by $i\in\mathrm{Fin}(n)$, cutting at
$k=i+1$. Its `singleLevi` uses $\mathrm{GL}_k$ and the smaller split odd
orthogonal group of rank $n-k$. `dynamicModel` supplies the cocharacter and
identifies the stabilizer, Levi, radical and scalar direction on points.
`flag_standard` gives containment of the minimal dynamic parabolic.
`single_separate` supplies a point in every other single stabilizer and
outside this one. The simple root count is bounded by the split rank, which
is $n$ by the split torus calculation.

Consequently `StandardFlags.coatomModels` supplies the standard coatom
models. `CoatomModels.realization` makes the same conjugation choice for
both the Levi and its rational data at each maximal proper parabolic. The
construction includes $n=0$, when the set of single cuts is empty.
