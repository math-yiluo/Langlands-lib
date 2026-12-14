# Generic coprimality from separate integral shifts

Let $A$ be the finite adele ring of $\mathbb Q$ and $Z$ its ring of integral
adeles. Suppose $P,Q$ are monic polynomials over $A$. For independent $s,t$
with the same translation-invariant probability law on $Z$,
`ae_isCoprime_eval` proves that $P(s)$ and $Q(t)$ generate the unit ideal of
$A$ almost surely.

At each place `commonNonunit` records failure of both unit conditions.
By `eventually_measure_nonunit` and the product formula for the measure of
a rectangle, outside a finite set the probability is at most
$\deg(P)\deg(Q)/p^2$. The sum converges by comparison with the sum of
reciprocal squares on the natural numbers, since distinct places correspond
to distinct primes. The first Borel–Cantelli lemma gives only finitely many
simultaneous failures almost surely. By `ae_eval_ne_zero` and countability
of the places, $P(s)$ also has no zero component almost surely. These are
the two hypotheses of `isCoprime_of_local`.

`ae_isCoprime_of_shifts` applies this result to measurable functions $f,g$
on an additive group with measurable addition and an s-finite left-invariant
measure. Suppose there is a measurable shift $L:Z^2\to E$ such that at each
$x$ the values $f(L(s,t)+x)$ and $g(L(s,t)+x)$ are monic polynomial functions
of $s$ and $t$ respectively. The polynomials may depend on $x$. Coprimality
is Borel by `measurableSet_isCoprime`, so exchanging the two almost-everywhere
quantifiers yields one shift giving coprime values almost everywhere. Left
invariance then removes the shift.
