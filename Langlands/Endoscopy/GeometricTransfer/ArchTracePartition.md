# Archimedean distributions over finite unions of geometric classes

This is a localization result for the distribution spaces of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, I.5.1–2, pp. 119–122. The partition here distinguishes geometric
semisimple classes. In particular it makes no assertion about separating
finer real stable classes within one geometric class.

`TraceClasses` presents a set \(U\) of semisimple rational points in an
archimedean connected reductive group with twist of finite geometric
outer order. A finite set of semisimple representatives is given, and a
semisimple point belongs to \(U\) exactly when it is geometrically twisted
conjugate to one of them. `parameters` is the image of this set under the
finite complex trace map. The equality criterion shows that `piece` at
each parameter is exactly the semisimple part of one geometric class.
Representatives of the same class give just one index. The empty set of
representatives is allowed.

With the indicated orbital integral and Lie group data, `sourceSum`,
`stableSum` and `auxiliarySum` give complex linear equivalences from the
products of the spaces over these pieces to the corresponding space over
\(U\). On quotient test functions all three maps evaluate by summing
the components. `stable_sum_iff` says that the auxiliary sum annihilates
tests with zero stable orbital integrals exactly when each component does.

The proof uses the Jordan property to identify the joint support and the
individual supports as inverse images under the trace map. On the source,
smoothness supplies cutoffs for the finite parameter set and its
singletons. The quotient topology from the compact stages then gives
`sourcePartition` via the disjoint neighborhoods of the parameter values.
The geometric distribution equivalence preserves the finite orbit support
condition. On the target, smoothness of the pullback along auxiliary
projection and geometric invariance give `TargetFibers`, whose two
partition results and stability criterion apply directly.
