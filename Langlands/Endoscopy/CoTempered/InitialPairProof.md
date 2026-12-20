# Lowering the pair of extra blocks

`initialPair` proves [InitialPairStatement](InitialPair.md), the tempered derivative calculation in AGIKMS, Lemma 7.2.2(3), pp. 123–124. Start with the dual of a highly non-tempered summand and write $n=2\alpha+1$. Assume the full derivative criterion, `InitialPairRules`, the inputs of `Setting` and the stated multiplicity and vanishing conditions on the original parameter $\phi_0$ and its member $\sigma_0$.

At current length $d$, the parameter is $\phi_0+2\{(b,d)\}$. The induction preserves the generator values of $\sigma_0$ on $\phi_0$. If $d$ is above all old lengths over $b$ and an old maximum exists, the pair also has the value at that maximum. Initially `Setting.restrict` gives the old values. For the maximum, `aligned_start` uses the lower-neighbor formula `Setting.lower_sign` of Lemma 7.1.3 and cancels the common nonzero correction, which is unchanged by adding a pair.

Every old length at least three has a predecessor two shorter in its class with a different value, by the criterion and initial vanishing. Since the old lengths over $b$ are odd, repeated passage to predecessors shows that if an odd $d$ is missing, all old lengths over $b$ are at most $d-2$ for $d\ge3$. If length one is missing there are no old blocks over $b$.

For $d\ge3$, `step` distinguishes two cases.

* If $(b,d)$ occurs in $\phi_0$, its old multiplicity is one. The difference of the old values forces the full derivative at multiplicity three to vanish. `InitialPairRules.previous` lowers two copies to an old length and preserves all old values.
* Otherwise the multiplicity is two. If $(b,d-2)$ occurs, it is an old maximum and has the same value as the pair. In either case the full derivative is nonzero. `InitialPairRules.full` and the criterion lower the pair, carry its value to $d-2$ and preserve the old values. The condition on the maximum therefore persists.

Both rules give a factor of two for two ordinary derivatives, in accordance with $D^2=2!D^{(2)}$ in Definition C.2.1, p. 167. By linearity `descend` accumulates $2^\alpha$ through the exponents $\alpha,\ldots,1$. For $n=1$ the product is empty and acts as the identity. If length one was absent over $b$, only the second case can occur, so the new generator inherits the original value at $n$. Finally, at all lengths at least two the multiplicities agree with those in $\phi_0$. The old values and predecessors persist, so `still_none` gives the required vanishing.
