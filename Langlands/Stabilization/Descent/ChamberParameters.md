# Positive systems for stable parameters

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.1.1, pp. 749–750, distinguish the fixing condition (1)
from the positive-system condition (2). In `StableParameters`, a `Pair`
satisfies (1). Its `classOf` in `Stab` already identifies pairs under
Weyl conjugacy and pointwise left correction by the connected
centralizer Weyl group.

`Chambers C` supplies the root actions and the positive sets
$\Sigma^+(\mu)$ in these coordinates. It requires compatibility of
the two actions, Galois transport of the positive sets and of the
centralizer groups, and that $W(\mu)$ fix $\mu$. Its `adjust` field is
the chamber property used in the proof of (3). For every $w$ a unique
$a\in W(\mu)$ makes $aw$ send $\Sigma^+(w^{-1}\mu)$ onto
$\Sigma^+(\mu)$. This is the input from simple transitivity on
positive systems. Constructing these data from a pinning is a separate
geometric step.

`Carries` imposes transport of the parameter and of its positive set.
By `based`, the `Normalized` condition that every $\omega(\sigma)$
carry $\sigma\mu$ to $\mu$ expresses (2). The `fibre` of a class is
the set of all its normalized pairs.

`ChamberParametersStatement` gives the following consequences.

* Equality of classes is equivalent to the single relation `Related`.
* For each pair there is exactly one normalized pair with the same
  parameter and the same pointwise left cosets $W(\mu)\omega(\sigma)$.
  This is (3), before taking Weyl conjugacy.
* Every class has a nonempty fibre.
* If the whole ambient Weyl group fixes $\mu$ and $W(\mu)$ is the
  whole Weyl group, the fibre consists just of $(\mu,1)$.

The last assertion isolates the parameter calculation used in
VII.9.7, p. 931. The two Weyl group hypotheses must be verified when
specializing to the exceptional central parameter there.
