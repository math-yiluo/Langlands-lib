# Endoscopic germs on individual transfer coordinates

`EndoscopicGermCoordinatesStatement` concerns a Levi $M$ of $X$ over a
nonarchimedean local field of characteristic zero. Let $D,U$ be the germ
centres on $M,X$ and $J$ the endoscopic integral of `ComparisonInputs`.
For every elliptic Levi datum $i$ choose stable fibres $B_i$ and a parameter
map $d_i$ satisfying `FibreGermMap` over $D$. The filter $K_i$ on
distributions uses nearness to $d_i^{-1}\{D.c\}$ with support in the
inverse image of `equisingularValues L D`.

## Hypotheses on the ambient data

For each $i$ write $S_j$ for the chosen extension of the stable integral
at ambient parameter $j$, $R_j$ for its proposed proper sum and $h_j$
for its top term. `TargetGermLocality` requires stable fibres and maps to
the parameter space of $U$ satisfying `FibreGermMap`. Write $Q_j$ for
the ambient `stableTests` chart and $p_j$ for the chosen ambient parameter
map. Take any raw auxiliary test $f$ that vanishes pointwise at every
auxiliary rational point $x$ with $p_j(Q_j.\mathrm{point}(x))=U.c$.
Then $S_j(\delta)$ and $R_j(\delta)$ must agree on the class of $f$
eventually along $K_i$. The family $h$ must be the Shalika
projections of $S_j-R_j$ over $U.c$ for these fibres.

`ReindexedProperGerms` requires the target proper decompositions with the
diagonal term from the Levi projection over $D.c$, and the lifted rows
of `ProperGermReindexing` for the intermediate terms $m$.

## Conclusions

Project the residual
$$ J-J\circ D.\mathrm{ordinary}-\mathrm{endoscopicMiddle}(m) $$
at $U.c$ to obtain $g$. This is the top term of the source expansion
on `equisingularSupport L`. If $\tau_i$ denotes dual Levi transfer and
$a_i$ the sum `endoscopicWeighted` of the transfers of the $h_j$ with
the matrix centre index coefficients, then
$$ a_i(\delta)=g(\tau_i\delta) \qquad\text{eventually in }K_i. $$
These are equalities of distributions. There are sets $W_i\in K_i$ such
that every tuple $b$ of stable geometric inputs with $b_i\in W_i$ satisfies
$$ \sum_i a_i(b_i)=g\left(\sum_i\tau_i b_i\right). $$
In particular the coordinate restrictions suffice independently of any
choice of a tuple lifting a given source distribution.

This is a consequence of the ordinary specialization of the argument in
Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.2.6 (2)–(7), pp. 268–270. Applying the projection to the
individual residual gives the coordinate assertion used here to strengthen
the independence of decomposition in (7). The source expansion concerns
the endoscopic side of Arthur, *A stable trace formula III*, §3, (3.3),
p. 30. The geometric parameter identifications and target locality are
hypotheses. Equality with the invariant germ is a separate comparison.
