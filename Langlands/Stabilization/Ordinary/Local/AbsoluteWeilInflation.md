# Inflation and restriction on the global Weil group

`AbsoluteWeilInflationStatement` isolates the restriction kernel in Arthur, *A stable trace formula III*, §8, proof of Lemma 8.1, pp. 120–121, following (8.5)–(8.6). The test with degree-one primes also applies when increasing the splitting field as in the proof of Lemma 8.2, p. 127. This is an auxiliary cocycle statement. It does not assert the global approximation of the endoscopic data in those lemmas.

Let $F$ be a number field. Use the projective limit $W$ of a transitive system of relative Weil groups over finite Galois subextensions of $\Omega/F$, for a fundamental class family compatible with restriction. The absolute case takes $\Omega$ to be an algebraic closure. Assume surjectivity of every projection and choose one continuous local-to-global Weil map $\theta_v$ at each finite place as in `WeilMapSystem.IsLocalWeilMap`. This imposes the compatibility with the relative maps up to conjugacy at each layer, including the geometric reciprocity convention. The statement does not supply these maps or prove surjectivity.

Fix a finite Galois layer $K/F$ and write $\pi:W\to\operatorname{Gal}(K/F)$ for the projection through $W_{K/F}$. Let $A$ be a Hausdorff topological abelian group isomorphic as a topological group to a product of copies of $\mathbf C^\times$, with the $W$-action induced by the given Galois action through $\pi$. The isomorphism with the product need not respect this action. For a continuous left cocycle $z:W\to A$, local neutrality at $v$ means that for a single $a_v\in A$,
$$
z(\theta_v(g))=a_v^{-1}\big(\theta_v(g)\cdot a_v\big)\qquad(g\in W_{F_v}).
$$
For any finite set $V$ of finite places, the following are equivalent.

* Local neutrality holds at all completely split places of $K/F$ outside $V$.
* There is a unique Galois cocycle $d$ such that $d\circ\pi=z$ and $[d]=1$ if and only if $[z]=1$.

It also suffices to have local neutrality below all but finitely many primes of $K$ of prime absolute norm. The classes use `TwistedConjugacy.cohomologySetoid`. The argument passes to the relative group by the closed commutator kernel formula, then uses detection of idèle class characters. In particular it requires no density assertion for lifts of Frobenius elements to $W$.
