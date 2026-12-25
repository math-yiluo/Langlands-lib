# Proof of induction on the transfer image

The theorem `endoscopicInductionLaws` proves `EndoscopicInductionLaws` from the
module `EndoscopicInductionStatement`. That statement is the deduction of
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.15, (1), p. 258, of induction for the descended endoscopic
integral from the individual formulas of II.1.14(i). The proof is linear
algebra on whole families of lifts and uses two results of the module
`WeightedQuotientProof`:

* `weightedFamilySum_single`: the weighted sum of a family concentrated at one
  index $k$ is the individual term at $k$;
* `endoscopicIntegral_transfer`: when the kernel of the transfer sum is
  contained in the kernel of the weighted sum, `endoscopicIntegral` evaluated
  on the transfer of a family equals the weighted sum of that family.

The module also proves `weightedFamilySum_apply`, which unfolds the weighted
sum of a family $b$ as $\sum_i J_i(b_i)$.

## The induced family

Write $\gamma$ as the transfer `leviTransferSum E U b` of a family $b$ with
$b_i \in U_i$. For each $i$, the transpose $(c'_i)^*$ of the constant term on
endoscopic tests sends $b_i$ to a distribution $t_i$ on the endoscopic space of
`D (j i)`, and $t_i$ lies in $V_{j(i)}$ by the hypothesis that the inductions
preserve the chosen subspaces. Place $t_i$ at index $j(i)$ with `Pi.single` and
sum over $i$ to obtain a family $y$ for $M$. If several indices $i$ have the
same value $j(i)$, their contributions are added.

The transfer of $y$ is $c^*\gamma$. Both sides are sums over $i$:
`weightedFamilySum_single` reduces the $i$-th term on the left to the transfer
of $t_i$, and `weightedFamilySum_apply` writes the right side termwise.
Evaluated on a test $x$ of $M$, the $i$-th terms are
$b_i\bigl(c'_i(\mathrm{transfer}_{D(j(i))}\,x)\bigr)$ and
$b_i\bigl(\mathrm{transfer}_{E(i)}(c\,x)\bigr)$, which agree by the commutative
square of test maps. Hence $c^*\gamma$ is in the range of the transfer sum to
$M$, which is the first conclusion.

## The integral

Rewrite $c^*\gamma$ as the transfer of $y$. The kernel inclusion for $M$ and
`endoscopicIntegral_transfer` turn the left side into the weighted sum of $y$,
which by linearity and `weightedFamilySum_single` is $\sum_i I_{j(i)}(t_i)$.
The individual formula of II.1.14(i) rewrites each term as
$\sum_l d_l\, f_l^{*}\bigl(J_{l,i}(b_i)\bigr)$.

On the right side, the kernel inclusion for each $L_l$ and
`endoscopicIntegral_transfer` turn the integral at $\gamma$ into the weighted
sum $\sum_i J_{l,i}(b_i)$ (by `weightedFamilySum_apply`). After pushing $f_l^*$
and the scalar $d_l$ through the sum over $i$, the two sides differ only in the
order of the finite sums over $i$ and $l$, and `Finset.sum_comm` exchanges them.
