# Local lifts of distributions on the source Levi

Let $M$ be a Levi of $X$ over a nonarchimedean local field of characteristic zero. Write $p$ for the parameter of the germ centre $D$ on $M$ and $c$ for its central value. Take a finite family `E : LeviTransfers L`. It includes surjectivity onto the geometric distributions on $M$ of the sum of ordinary dual transfers from the stable geometric distributions on the auxiliary Levi spaces.

For each datum $i$, choose a continuous parameter $q_i$ downstairs on its target with values in the space of $p$. It is read upstairs through the auxiliary projection and satisfies the regular stable invariance condition of `StableParameter`. The additional conditions `MatchingGermParameter` are as follows.

* The selected regular target rows determine the stable test quotient.
* The parameter is invariant under rational conjugation on all points downstairs.
* Every nonzero coefficient in a matching row joins indices with equal parameters.

## Statement

`LeviGermLiftingStatement` gives two conclusions.

1. For **any** parameter set $U$, a geometric distribution in `supportedOn` over $U$ has a preimage under the transfer sum whose coordinates belong to the corresponding `supportedOn` over $U$. Here `supportedOn` is the sum of the local duals indexed by the elements of $U$.
2. Let $\Omega$ be the values of $p$ on rational equisingular semisimple classes of $M$ relative to $X$. The filter `leviGermFilter` on coordinate $i$ imposes membership in `stableGeom` and support over $\Omega$, together with support over arbitrarily small neighbourhoods of $c$ in the common parameter. There exists a filter on tuples satisfying `LocalGermLifts` for these coordinate filters. Thus each coordinate tends to its specified filter and the transfer image of every large set of tuples contains all sufficiently near inputs in `equisingularSupport L`.

## Origin and scope

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.2.6 (5), p. 269, use I.5.7 to decompose a nearby distribution and then choose the lifts with matching semisimple support. This statement isolates the support argument for a common parameter. A common clopen cutoff on the finitely many parameter values occurring in a lift suffices. The filter conclusion supplies the lifting hypothesis of `EndoscopicGermExpansion` for the specified filters. In Arthur, *A stable trace formula III*, §3, p. 30, the corresponding expansion occurs in (3.3).

The assertion assumes geometric surjectivity. Applying it to the geometric setting also requires constructing the matching parameters, identifying their fibres with the relevant semisimple classes and relating the target parameter condition to equisingularity and proximity on each target. The statement alone makes no such identification.
