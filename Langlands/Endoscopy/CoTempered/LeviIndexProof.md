# Transport of the full matching identity

`leviIndex` proves `LeviIndexStatement` by comparing the two sides of
the trace identity separately.

Let $l=(1,\epsilon)$ and $m=\alpha^{-1}(l)$ for the automorphism
$\alpha$ attached to the given lift. On a summand with extension $A$
and representation $\pi$, write $T$ for the finite-rank integrated
action of the source test, so that the twisted distribution is
$\operatorname{tr}(TA)$ (`twistedDistribution_apply`). Left translation
by $m$ changes the integrated action to $\pi(m)T$
(`Hecke.integratedAction_leftTranslate`). The finite-rank cyclic trace
identity `FiniteRankEnd.trace_comp_of_hasNoetherianRange`, applied to
$TA$ and $\pi(m)$, gives

$$
\operatorname{tr}(\pi(m)TA)=\operatorname{tr}(TA\pi(m))
  =\operatorname{tr}(T\pi(l)A).
$$

The last equality uses the intertwining property
$A\pi(m)=\pi(l)A$ of the actual extension. This is the private lemma
`move`. Summing with unchanged Arthur weights, and using the first
component of `Classification.localIndex` on the residual group, which
under `B.TrivialEndpoint` writes the table index as `B.correction`
times the subgroup index, proves `pointTrace_original`.

On each target factor the same index calculation identifies `pointStable`
with the table distribution `Generic.tableStable` multiplied by that
factor's correction. Bilinearity of the distribution tensor product and
linearity in the test then show that evaluating `pointTarget` on a test
scaled by `ratio`, the quotient $d(G_0)/(d(G_+)d(G_-))$, produces the
residual correction $d(G_0)$ times `rowTarget` (`pointTarget_ratio`).

Scalar multiplication preserves the support condition `Supported`. The
forward implication applies the original identity and cancels the
nonzero residual correction. For the reverse implication the source
translation `original` is surjective, being a linear equivalence, and
the inverse ratio rescales the target back to the required coordinates.

Finally, at any point in the support of the tensor of $g$ with a finite
sum `LeviCycles.sumTest`, some term of that sum is nonzero. Both
residual coordinates therefore belong to their identity components.
Evaluating the tensor distributions and expanding the sum gives $S(g)$
times the sum of the endoscopic values. The argument includes the empty
sum, $n=0$.
