# Transfer from a single connected identity

AGIKMS (arXiv:2410.13504v3), §2.1, Lemmas 2.1.4–2.1.6, obtain independence
of the inducing Whittaker functional and comparison with the connected
coefficient. Here the connected coefficient equation is needed for just
one nonzero inducing functional. The Weyl representative lies in the
subgroup. The conclusions are at a parameter where the two Weyl integrals
realize the operators with corresponding quotient measures.

`JacquetRestriction` records full and connected continuations using the
same region, with the subgroup cell and compact subgroup obtained by
restriction. `JacquetCell.Continues.smul` scales a continuation by any
constant, including zero, by linearity of integration and analyticity
along flat sections.

* In the one-coordinate case $\omega=(a\ell)T$, `smul_eval` compares the
  two continued integrals by projecting a flat lift and comparing on the
  convergence region. Applying this on both sides and using `project_weyl`
  proves `JacquetRestriction.coefficient`. The identity projection applies
  to a Levi inside the subgroup or to the full restriction of a Levi action.
  No reflection in the Levi is needed here.
* For the two conjugate summands, `Reflection.multiples` uses the
  one-dimensional space of inducing Whittaker functionals on the chosen
  constituent. Both entries of `Component.pair` are multiples $a\ell,b\ell$
  of the same nonzero functional. The resulting coordinates use
  `Reflection.coordinates`. This uses multiplicity one only on the
  connected Levi.
* `JacquetRestriction.coefficient_of_multiples` uses the reflection
  symmetries of the cells and commutation of the Weyl representative with
  the reflection. It scales the single connected identity by $a$ and $b$
  and applies `JacquetPair.coefficient` to the scaled continuations.
  In particular the coefficient is unchanged for all such choices of
  $\omega$ given the indicated full continuations.

The connected identity, the original continuation data and the geometric
hypotheses on the cells and representatives remain inputs.
