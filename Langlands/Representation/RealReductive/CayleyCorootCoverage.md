# Detecting all singular roots by coroot signs

Let $\alpha_i$ be a finite, pairwise strongly orthogonal family of real
roots on a θ-stable Cartan, with real triples and coroots $H_i$. Suppose
all the $\alpha_i$ vanish on a set $U$ in the Cartan. The theorem
`cover_of_regularOnNegativeCorootRoots` assumes two exclusions.

* No root vanishing on $U$ vanishes on every $H_i$.
* No root vanishing on $U$ has $\exp(\pi i\gamma(H_i))=-1$ for any $i$.

Then every root vanishing on $U$ is one of the $\pm\alpha_i$.

## Root strings

This is a real Cartan analogue of the single-wall argument in
`CayleyWallSingularityTest`. Complexifying the real triple and applying
`exists_int_of_lie_eq_smul` gives integral weights. The second exclusion
therefore forces every evaluation of a root vanishing on $U$ on a selected
coroot to be even. If $\gamma(H_i)>0$ and $\gamma\ne\alpha_i$, then
$\gamma-\alpha_i$ is a root. Indeed the lowering operator cannot kill a
nonzero vector of this positive weight, since the reversed triple would
have a primitive vector of negative weight.

Induct on a finite set of indices outside which the evaluations vanish.
For the empty set use the first exclusion. At index $i$ negate the root if
necessary, then induct on half its nonnegative weight. At zero the index
can be removed. At positive weight, subtraction of $\alpha_i$ preserves
vanishing on $U$ and every other coroot evaluation by strong orthogonality.
If the difference is already a listed root up to sign, the original root
would be a double root, zero, or a forbidden sum or difference. Thus the
only positive case is $\alpha_i$ itself.

## Relative family

For `relativeCorootFamilyOfNegativeTests`, take $U$ to be the common split
kernel together with the compact vector $X$. The real roots vanish on $X$.
For any split vector $Z$, subtracting
$\sum_i \operatorname{Re}(\alpha_i(Z))H_i/2$ puts it in the common kernel.
Consequently a form vanishing there and on all $H_i$ vanishes on the whole
split part. Regularity at $X$ for roots vanishing on that split part gives
the first exclusion. The other regularity tests concern just the elements
of `negativeCorootRoots` killing the common split kernel.
