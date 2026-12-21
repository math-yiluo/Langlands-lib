# Detecting the kernel on completed points

`completedTorusKernel` proves [the torus kernel
statement](CompletedTorusKernel.md) `CompletedTorusKernelStatement`. The
argument uses geometric Frobenius throughout, including the induced
automorphism on integral points. It gives the cohomological step in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Lemma 8.2.6, printed
p. 144. In Ngô's proof a representative \(j\) of the class and a coset
representative \(g\) satisfy \(g^{-1}j\sigma(g)\in G(\bar{\mathcal O}_v)\),
and every such element is \(\sigma\)-conjugate to the neutral element. The
last paragraph below proves this step and its converse.

Start with the comparison and the vanishing on inertia from
`completedTorusComparison`. If \(u\) represents the class \(c\), choose
\(b\) trivializing its restriction to inertia and use
\(w(v)=b^{-1}u(v)v(b)\). Local constancy follows from the orbit statement
of `completedCocycle`. By `cyclicCocycle`, the value \(a\) of \(w\) at the
Frobenius lift is inertia fixed. The comparison sends \(c\) to the twist
of \(x=j(a)\).

Map \(w\) into the target. `completedPointDescent` gives a commutative
square identifying its completed Frobenius value with \(f(x)\).
`completedCocycle` applied to the unit cocycle and the mapped cocycle
shows that neutrality is equivalent to \(g^{-1}\sigma(g)=f(x)\).

For another representative \(z\), write \(\phi\) for the Picard projection.
Equality in the coinvariants gives
\[
 \phi(xz^{-1})=p\sigma(p)^{-1}.
\]
Lift \(p\) to \(d\) and put \(k=d^{-1}xz^{-1}\sigma(d)\). Since \(k\) is
integral, `completedLang` gives \(b\) with \(k\sigma(b)=b\). Thus
\((db)^{-1}x\sigma(db)=z\). Right multiplication by \(f(db)\) and its
inverse carry solutions of the two coboundary equations to one another.

Finally, if \(g^{-1}f(z)\sigma(g)\) lies in the integral subgroup of the
target, apply `completedLang` there to obtain \(b\) satisfying
\(g^{-1}f(z)\sigma(g)\sigma(b)=b\). Then \((gb)^{-1}\) solves the
coboundary equation. Conversely, the inverse of any solution conjugates
\(f(z)\) to the identity under Frobenius conjugation.
