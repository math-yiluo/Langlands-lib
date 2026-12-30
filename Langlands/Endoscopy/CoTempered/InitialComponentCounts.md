# Multiplicity transport across an index-two component

`InitialComponentCountsStatement` is a derived coefficient calculation for the initial case of AGIKMS, §7.3 (arXiv:2410.13504v3, Lemma 7.2.2 and the following initial case, printed pp. 122–129). It concerns the representation-theoretic duality used when changing the sign of the Jacquet exponent. It is an internal consequence of the rational and twisted Aubert constructions.

Let the distinguished open subgroup of a local group have index two, with the rational realization `E` over a nonarchimedean local field. Fix a terminal complex and a match `m` of its family with this realization. Then the assembled full-group endofunctor preserves finite length and short exact sequences of finite-length representations.

Write $A$ for its effect on the exact Grothendieck group and $T$ for twisting by the center correction $\chi$ of `Z`. Fix the smooth models `M`, a Haar measure on the subgroup and an open kernel for $\chi$. Suppose `ComponentEuler.LabelTerms` holds in the prescribed degree for every admissible irreducible label. This includes the inner and outer character terms, the rank relation and the model computation. Then for every virtual class $x$ and label $\pi$,

$$[T^{-1} A x : M.\mathrm{dual}(\pi)] = [x : \pi].$$

In particular take smooth representations $X,Y$ with $X$ of finite length on restriction and with the assembled image of $X$ equivalent to $\chi\otimes Y$. For every $n$ the Jordan–Hölder count of the model of $\pi$ in $X$ is $n$ if and only if that of the dual model in $Y$ is $n$. The comparison uses full-group labels even when two different extensions restrict to the same representation. Applying it to particular induction or Jacquet objects requires further comparisons of those objects.
