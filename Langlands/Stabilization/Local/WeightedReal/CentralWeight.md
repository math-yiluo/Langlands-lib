# Central translations of normalized chamber maps

`CentralWeightStatement` isolates the invariance needed to modulate a
weighted trace by a character of the projected height in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. I, V.1.2, pp. 468–471.
It is a consequence of the chamber transition law and the form of the
correction in `ContinuedWeight`.

Take a finite root set $R$ satisfying `IsRootSet`, a real subspace $a$,
and isometric isomorphisms $N_S(x):H\to K_S$ of complex inner product
spaces for $x\in a^*$. Assume `RankOneTransitions`, so for chambers $S,T$
adjacent along $v$ the transition $N_S(x)N_T(x)^{-1}$ depends only on
$x(v)$. Let $c$ vanish on every restricted root. Suppose some chamber $P$
satisfies $N_P(x+c)=N_P(x)$ at every $x$. This holds, for example, if the
maps on the inducing chamber are the identity.

Then $N_S(x+c)=N_S(x)$ for every chamber and every parameter. For any
subset $A$ of $R$ and any pair of scalar factor families $r,s$, both
`canonicalBlock` with identity endomorphisms and its `weightedSum` are
unchanged by this translation of the base, at every displacement. Hence
`continuedWeight` is unchanged as well. Equality here compares the
expressions defining the weights. Convergence of the chamber sum at zero
requires separate regularity hypotheses, as in `ContinuedWeightStatement`.
The invariance uses only that the scalar correction is evaluated along
restricted root lines. It also applies when some factors are singular at
the base.
