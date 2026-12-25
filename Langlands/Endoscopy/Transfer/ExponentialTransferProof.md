# Ordinary transfer near the identity: the proof

`Exponential.exponentialTransfer` proves `Exponential.ExponentialTransferStatement`.
From the test transport of `ExponentialOrbitalStatement`, a `Neighborhood`
satisfying `Neighborhood.Relative`, and normalized Lie algebra transfer
`LieTrace.OrdinaryTransfer`, it deduces `Descent.AtIdentity` for the given
ordinary group datum. The statement and its notation are explained in
`ExponentialTransfer.md`. Write $d(X)$ for `Weighted.lieDiscriminantFactor`,
$a$ for `Neighborhood.group` and $b$ for `Neighborhood.lie`.

## One scalar for the whole neighborhood

The private lemma `Neighborhood.constant` gives $c\in\mathbb C$ with
$a_{p,i}=c\,b_{p,i}$ for every row $p$ of the neighborhood and every entry $i$
of its source Lie transversal.

- If some row $q$ has an entry $j$, then
  $b_{q,j}=\Delta(Y_q,X_j)\,d(X_j)/d(Y_q)$ is nonzero. The factor $\Delta$ is
  nonzero on the matching fibre by `LieKernel.OrdinaryData.support`, and the
  two discriminant factors are nonzero by `Row.src_det` and `Row.nonzero`. Put
  $c=a_{q,j}/b_{q,j}$. The relative identity
  $a_{p,i}b_{q,j}=a_{q,j}b_{p,i}$ then gives $a_{p,i}=c\,b_{p,i}$, also for
  rows $p\neq q$.
- If no row of the neighborhood has an entry, so that every matching fibre is
  empty, the condition is vacuous and the proof takes $c=1$.

## Linearity of the stable integral

The private lemma `Neighborhood.stable_smul` shows
`Descent.stable Y p (c • g) = c * Descent.stable Y p g`. The stable orbital
integral is the finite sum, over the stable representatives, of the linear
forms `SimultaneousTransfer.integrateForms` built from the convergence
hypothesis `StableSpace.s`. Hence it is complex linear in the test.

## The main argument

Let $f$ be a source test.

1. The first part of `ExponentialOrbitalStatement`, applied with the chart `L`
   and the trivial character `Neighborhood.trivial`, gives a Lie test $t$. At
   every chart point $x$ whose exponential is a regular source point $p$, the
   source orbital integral of $f$ at $p$ equals the Lie orbital integral of $t$
   at $x$ for the same quotient measure.
2. `LieTrace.OrdinaryTransfer` gives a Lie test $s$ on the target Lie algebra
   that matches $t$ on every row of `D.rows`, for all transversals.
3. The second part of `ExponentialOrbitalStatement`, applied with the chart `M`
   and the lift `B`, gives an auxiliary target test $g$. At every point of
   `B.W` above an exponential of a chart point $x$, with the full centralizer
   and matching quotient measure, the auxiliary orbital integral of $g$ equals
   the Lie orbital integral of $s$ at $x$.

The target test is $c\,g$. The set of rows $\delta$ with $\delta\in V$ belongs
to `comap (fun p => p.val.val) (𝓝 1)` because `Neighborhood.near` gives
$V\in\mathcal N(1)$. For such a row let $r$ be the `Row` attached to it, $y$
its Lie row and $d=d(y)$, nonzero by `Row.nonzero`.

- Source side. Reindex `Descent.sum` by `Row.src` over the Lie transversal of
  the matching fibre. Since `LieKernel.Kernel.J` is $d(X)$ times the Lie orbital
  integral, step 1, `Row.src_measure` and $a_i=c\,b_i$ give
  $$c\sum_i\Delta(y,X_i)\,J(X_i,t)=d\cdot\texttt{Descent.sum}(\delta,f).$$
- Target side. Reindex `Descent.stable` by `Row.tgt` over the Lie transversal
  of the stable class of $y$. Step 3, with `Row.tgt_lift`, `Row.tgt_full` and
  `Row.tgt_measure`, and the constancy `Row.tgt_det` of $d$ on this transversal
  give
  $$\sum_j J(T_j,s)=d\cdot\texttt{Descent.stable}(\delta,g).$$
- The matching identity of step 2 at the row $y$ (`Row.ambient`), for the
  transversals of $r$, equates the two left-hand sides up to the factor $c$.
  With `Neighborhood.stable_smul` this gives
  $d\cdot\texttt{Descent.stable}(\delta,c\,g)=d\cdot\texttt{Descent.sum}(\delta,f)$,
  and cancelling $d$ gives the required equation.

A row whose matching fibre is empty needs no separate argument: its source sum
is zero, and the same computation shows that the stable integral of $c\,g$
vanishes there.
