# Absolute character matching at infinity

`KPArchMatchedCharacterStatement` is an internal normalization lemma for the
positive factors `KPManifoldTraceFactor` of `KPDiscreteWordComparisonStatement`.
Let $G$ be a second countable locally compact real Lie group with finitely many
connected components and left Haar measure $\mu$. Fix a finite group $A$, a
homomorphism $j:A\to Z(G)$ and a character $\epsilon:A\to\mathbb C^\times$.
Take an irreducible unitary Hilbert representation $\pi$ admissible for a
compact subgroup $U$ of $G$, and an irreducible unitary representation $\sigma$
of $\mathrm{GL}_2(K\otimes_\mathbb Q\mathbb R)$ for a number field $K$.
Use any left Haar measure $\nu$ for the latter group.

Write $q(b)=\operatorname{tr}\pi(b)$ and $t(f)=\operatorname{tr}\sigma(f)$ for
the traces of smooth compactly supported tests. Suppose $M$ is a complex
linear subspace of pairs $(b,f)$ such that

* $b(j(a)x)=\epsilon(a)^{-1}b(x)$ for every $a$ and $x$,
* $|t(f)|=|q(b)|$ throughout $M$, and
* $t(f)\ne 0$ for at least one pair in $M$.

Then $\pi(j(a))=\epsilon(a)I$, and there is one complex number $z$ of
modulus one with $t(f)=zq(b)$ on all of $M$. Furthermore
$s\mapsto q(\texttt{kpArchTestSquare}(\mu,j,\epsilon,s))$ is a
`KPManifoldTraceFactor` for $G$.

This formulation comes from the linearity of the trace on trace-class
operators, the action of a central translation on an integrated test, and
the projected autocorrelation identity in `KPArchTestSquareStatement`.
The matching relation and the absolute character identity are hypotheses.
The statement imposes no choice of transfer map or orbital integrals.
