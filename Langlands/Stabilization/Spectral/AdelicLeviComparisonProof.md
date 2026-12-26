# Proof of the first two terms of the proper Levi comparison

The theorem `adelicLeviComparison` proves `AdelicLeviComparisonStatement`,
the step at one pair of labels $(\nu,c^V)$ in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. II, X.5.8,
pp. 1217–1218, and X.5.11, p. 1219, in the form described in
`AdelicLeviComparison.md`. The proof reduces the infinite evaluation
$\sum'_i W_i a_i$ of a `LeviCharacter` to one finite evaluation
`LeviEvaluation` and then applies `adelicWeightedTransfer` and
`adelicDiscreteDecomposition`.

## Finite active sets

* `LeviCharacter.finite_part`: if $d$ is semi-finite, the active set of the
  projection `S.part d V ν c` is finite. An active index has a nonzero
  value $W_i$, so by the field `visible` of `LeviCharacter` its constituent
  has a trace on the common compact types `W.types`. The field
  `finite_at_label` of `AdelicSpectrum.IsSemiFinite` (X.5.3(iv)) bounds
  these indices by a finite set.
* The active set of `B.atPair V ν c` is finite: `adelicDiscreteDecomposition`
  gives semi-finiteness of `B.coefficients`, so `finite_part` applies to it,
  and the projection formula of the same theorem identifies
  `S.part B.coefficients V ν c` with `B.atPair V ν c`.
* `LeviCharacter.finite_transferred`: let $i$ be active for the coefficient
  row of a matching source pair $p$ of the datum $j\in E(V)$. Since that
  coefficient is nonzero, the field `labels` of the controls of the transfer
  rows relates the source infinitesimal character $p_1$ to its destination
  `rows.dest p.1`. Since $p$ maps to $\nu$, $p_1$ is also related to $\nu$,
  and uniqueness of the related target character
  (`rows.center.existsUnique_iff`) gives `rows.dest p.1 = ν`. Together with
  `visible`, the pair $(p,i)$ lies in the incidence set
  `rows.incidence V ν` of the datum at the types `W.types`. This set is
  finite by `TransferRows.Controls.finite_incidence`, applied with the
  semi-finiteness of the stable source coefficients (the first part of the
  field `induction` of `DiscreteSource.Inputs`) and with the level $\mathrm{ram}\cup r_j\subseteq V$ given by the field
  `level` of the family. Hence $i$ lies in the image of a finite set under
  the second projection, and `transferred` lies in the union of these images
  over the finite set `B.E V`.

## Evaluation of the endoscopic sum

Let $A$ be the union of `transferred` and the active set of `B.atPair`. It
is finite, and $W_i\ne0$ for every $i\in A$. The private construction
`restrict` builds the `LeviEvaluation` with active list $A$ and the same
types, measures, factors and local values. For every coefficient family $a$
whose active set lies in $A$, `restrict_eq` shows $\sum'_i W_i a_i =$
`(restrict …).eval a` by `tsum_eq_sum`: outside $A$ either $W_i=0$ or
$a_i=0$. This applies to the coefficient row of each matching source pair
and to `B.atPair`. The individual comparisons `Compares` therefore become
the hypothesis `WeightedComparison` for this finite evaluation.
`adelicWeightedTransfer` gives the finite support of the restricted
endoscopic values for each $j\in E(V)$ and the identity of
`B.weightedEndoscopic ν c e` with the finite evaluation of `B.atPair`;
`restrict_eq` turns the latter back into $\sum'_i W_i\,(\texttt{B.atPair})_i$.

## The two consequences

For `B.Exhausts true` and a stable part $A$, the last clause of
`adelicDiscreteDecomposition` gives semi-finiteness of
$b=\texttt{B.stableCoefficients}\ A\ d$, so `finite_part` gives the
finiteness of its active set, and the projection formula
`S.part b V ν c = S.part d V ν c - B.atPair V ν c`. Both series on the right
have finitely many nonzero terms, so `LeviCharacter.eval_sub` subtracts
their sums. With the evaluation of the endoscopic sum this is the
difference of the first two terms on p. 1217.

If `S.part d V ν c = B.atPair V ν c`, rewriting the evaluation of the
endoscopic sum gives the last clause, used in X.5.11.
