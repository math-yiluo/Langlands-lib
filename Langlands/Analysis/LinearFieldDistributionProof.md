# Vanishing of eigendistributions by elimination and local annihilation

The proof of `LinearFieldDistributionVanishing` combines two arguments developed for this criterion in `LinearFieldGerms` and `LinearFieldElimination`.

Suppose the support inside the domain is nonempty. Elimination, starting with all fields and the constant multiplier one, produces a smooth field $F$ vanishing there and a smooth complex function $b$ with the following properties. Each component of $F$ has bounded derivative length along the original fields, $\operatorname{Im} b(x)\ne 0$ at some point $x$ of this support, and each joint eigengerm $S$ at $x$ satisfies
$$
S(da(F))=S(ba)
$$
for tests supported sufficiently close to $x$.

Starting with the original nonzero germ at $x$, apply `clear` successively to the components of $F$ in a basis of the ambient space. The result is a nonzero joint eigengerm annihilated by every component. The test $da(F)$ is a sum of those components times the corresponding directional derivatives of $a$. Each derivative has support inside that of $a$. Hence $S(ba)=0$ for all sufficiently localized tests, forcing $b(x)=0$, a contradiction. The support inside the domain is therefore empty. Local vanishing on the domain gives vanishing on every test by `isVanishingOn_of_locallyVanishing`.
