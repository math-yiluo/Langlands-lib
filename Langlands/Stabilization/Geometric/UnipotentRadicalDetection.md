# Recovering a measure on radical cells from finitely many tests

`UnipotentRadicalDetectionStatement` gives a uniqueness principle for the
measures used in ordinary unipotent induction. This is a deduction from
radical support, finite orbital measure expansion and interpolation on
unipotent classes, motivated by the adjoint pairing and change of places in
Arthur, *A stable trace formula I. General expansions*, §1 (1.4), (1.7)
and §2, pp. 30–34.

Fix a Levi induction, a finite target unipotent series $P$ and a label
$y$ of a Levi unipotent series $Q$. Work on the height domain of the
component $j$ over the target index of $y$. Let $J$ be the finite set of
classes of rational unipotents there, modulo conjugation over the chosen
places. For each $d\in J$ use the pure representative and the quotient
measure given by `P.componentRatios`. Write $O_d$ for the corresponding
orbital integral and $\mu_d$ for the image measure on the height domain.

There are ambient tests $t_b$, one for each $b\in J$, with
$O_d(t_b)=\delta_{db}$. They work simultaneously for all sigma-finite
conjugation invariant measures $\rho$ concentrated on `I.cells Q y`.
These cells require open intersection with a radical translate for some
parabolic with the specified Levi. For every such measure there are
nonnegative real numbers $c_b$ with
$$
  \rho=\sum_{b\in J} c_b\mu_b,\qquad
  c_b=\int t_b(j,a)\,d\rho(a).
$$
The coefficient $c_b$ is nonzero exactly when the orbit of the pure
representative has nonzero measure. For every ambient test $f$, the
restriction to this component is integrable and
$$
  \int f(j,a)\,d\rho(a)=
  \sum_{b\in J}\left(\int t_b(j,a)\,d\rho(a)\right) O_b(f).
$$

Thus agreement on the $t_b$ implies equality of measures under the given
hypotheses. In particular any two `RadicalMeasure` witnesses for this
Levi label have the same underlying measure. Existence of a witness is a
separate question.
