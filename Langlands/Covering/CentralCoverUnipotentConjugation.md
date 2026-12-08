# Conjugation of unipotent lifts

Let \(N\) be the adelic image in \(G(\mathbb A_F)\) of an affine
unipotent group scheme locally of finite type over a number field \(F\).
Let \(\pi:E\to G(\mathbb A_F)\) be a finite central covering, and let
\(j:N\to E\) and \(j':N'\to E\) be homomorphic lifts of their subgroup
inclusions. `CoverUnipotentConjugationStatement` asserts that if
conjugation by \(\pi(g)\) carries \(N\) into \(N'\), then
\[
g j(n) g^{-1} = j'\bigl(\pi(g)n\pi(g)^{-1}\bigr)
\qquad(n\in N).
\]
`coverUnipotentConjugation` proves this proposition.

The positive power maps are surjective on \(N\) because
`unipotentPointPowers` gives positive roots on the adelic points of
the source group scheme. In particular every \(n\in N\) is the
\(|\ker\pi|\)-th power of some \(n_0\in N\). Two homomorphisms lifting the
same map agree on \(n\). Their values on \(n_0\) differ by an element of
the central kernel, which is killed by that power. The two maps in the
conjugation identity are homomorphisms with equal projection, so this
argument identifies them.

Taking \(N'=N\) gives the compatibility with normalizing elements used
in Mœglin–Waldspurger, *Spectral Decomposition and Eisenstein Series*,
§I.1.3 (3) and (4).
