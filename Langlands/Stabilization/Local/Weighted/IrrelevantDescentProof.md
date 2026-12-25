# Induction on the dimension of an irrelevant Levi

`irrelevantDescentLaws` proves `IrrelevantDescentLaws` following
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.14(iii), (7)–(10) and (22).

The supremum of the spaces `I k` lies in the kernel of
`endoscopicWeighted E m S` once each `I k` does (`iSup_le`). Use strong
induction on $k$. The support reduction bounds `I k` by the join of the
spaces `I r` for $r<k$ and the span of `B k`. The first lies in the kernel by
the induction hypotheses for all $r<k$. For the second, `Submodule.span_le`
reduces the claim to a single generator $x$ in `B k`.

Expand `endoscopicWeighted` on $x$ as the sum over the parameters $t$ and
substitute the given stable descent identity at every parameter, which
turns the summand into $\sum_l c(l,t)\,X(l,t)$. Interchange the two finite
sums. For each Levi index $l$, reindex the parameter sum by the given
equivalence $e$ from the disjoint union of the groups $Z_i$ and use
`Fintype.sum_sigma` to split it into the coset sums over each $Z_i$. Since
the coefficient is constant on each coset, pull $c(l,e(i,1))$ out of the
inner sum. If that coefficient is zero, or all the terms on the coset are
zero, the coset contributes zero. In the last case the terms
$z\mapsto X(l,e(i,z))$ satisfy `IrrelevantCoset`, and
`IrrelevantCoset.sum_eq_zero` of the module `IrrelevantCancellationProof`
(the vanishing of the coset sum (10), derived from the character sums of
(22)) shows that the inner sum vanishes. Thus every generator lies in the
kernel, as required.
