# Orthogonal simple roots for a fixed root

The signed root calculation in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§5.2–5.3, pp. 148–151, uses the distinction between indivisible and doubled restrictions. `DiagramCycleDescent` gives a root-theoretic step for treating the indivisible case by height. It uses the exchange criterion of `DiagramCycleDouble`.

Let $i$ be a positive root fixed by a based automorphism $\theta$. Suppose $i$ cannot be written as $a+\theta a$ with $a$ a root. `exists_descent` constructs a `Descent` for $i$, consisting of a simple root and proofs that the roots in its orbit are pairwise orthogonal and all pair positively with $i$.

Choose a simple root pairing positively with $i$ by the positive-root expansion. The base and the pairings with $i$ are preserved along its orbit. If two distinct orbit members $a,b$ were nonorthogonal, their Cartan entries would both be $-1$ by the cycle bounds and the reflection formula. Thus $c=a+b$ would be a root with coroot $a^\vee+b^\vee$. Its two Cartan entries against $i$ would each be at least two. The list of integral Cartan pairs for a reduced root datum forces $i=c$. Since $i$ is fixed, the first return on $i$ is $\theta$ itself, so `first_return` gives $\theta a=b$, a contradiction.
