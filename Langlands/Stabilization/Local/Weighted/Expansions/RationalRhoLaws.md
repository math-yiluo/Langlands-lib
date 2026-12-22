# Evaluation and projection of rational orbital coefficients

`RationalRhoLawsStatement` combines three linear properties of the
coefficients in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.3.3(i), p. 283, II.3.4(1), p. 284 and the observation
II.3.4(3), p. 285. Work in split coordinates with a single positive
denominator $N$, residue-normalized absolute value and fixed measures.
The distribution space at the filter $L$ has a chosen basis $B_i$. In the
orbital application the filter specifies a semisimple class, the basis
consists of normalized orbital integrals and $r$ is test restriction.

* `RationalRhoEvaluationStatement` gives membership of the class sums and
  the tensor value on each generator. Testing against $f$ multiplies the
  germ by $B_i(rf)$. Applying the sign $(-1)^n$ of the inversion in
  II.3.2(3) has the same effect on the germ.
* `RationalRhoClassProjectionStatement` uses a subset $S'\subseteq S$ of
  numerator roots and assumes $\operatorname{im} r\subseteq\operatorname{im} r'$.
  The weights on the bases of $J$ in $S$ agree with the primed weights
  on retained bases and vanish on all others. Classes for $S'$ are
  classes for $S$. The smaller logarithmic space includes into the larger
  one, and the primed annihilator is contained in the unprimed one. The
  tensor map induced by inclusion and quotient projection carries the
  primed coefficient to the unprimed one. This coefficient vanishes if
  the class is absent from $S'$.
* `RationalRhoEmptyStatement` gives the rank zero formula with identity
  test restriction and empty basis of weight one. The annihilator is
  zero and the coefficient sends $\gamma$ to $1\otimes[\gamma]$.

For II.3.3(i) use $S'=S\cap J$. Every basis of the given class is retained
and the two germ spaces coincide. With equal restriction maps the support
condition models the omission of zero vectors in II.3.4(3), within the
same rational coordinates. These conclusions assume the indicated range
inclusion and weight identities. No group associated to a lattice is
required for the general subset formula.
