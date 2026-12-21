# Recovering a fixed semisimple element on a moving slice

`SemisimpleRecoveryStatement` gives a sufficient condition for uniform
support in the outer quotient in `MovingUnitTermStatement`. This is a
derived step in the centralizer descent of Arthur, *The local behaviour
of weighted orbital integrals*, §6 (6.1)–(6.2), pp. 250–251, applied to
the deformations of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1.5, pp. 194–195. The module states the two
assertions below without proof.

## A selector on the algebra

Let $F$ be a nonarchimedean local field of characteristic zero and $A$ a
nonzero finite-dimensional associative unital $F$-algebra with its module
topology. Let $S,Y\in A$ commute, with left multiplication by $S$
semisimple and $Y-S$ nilpotent. `FixedSelectorStatement` asks for a
continuous map $r:A\to A$ equivariant for conjugation by every unit and
satisfying $r(x)=S$ for all $x$ near $Y$ that commute with $S$. The value
is prescribed even when $x-S$ is no longer nilpotent.

The motivation is `semisimplePolynomialSelector` in
`Langlands.HarmonicAnalysis.UnitConjugation.SemisimplePolynomialSelector`.
A polynomial selector for a fixed separable equation can be extended by
zero off its invariant clopen domain. On the centralizer algebra of $S$,
the root $S$ is central. Its conjugacy orbit is a singleton, open among
roots by `separableRootOrbitClopen`. This explains the local constancy
required on the commuting slice.

## Uniform compactness

Let $B$ be a twisted space $X$ for a topological group $G$. Fix $s,p\in X$
and a subgroup $H$ centralizing $s$ such that the orbit map
$H\backslash G\to X$ at $s$ is proper. Suppose a proper map $i:X\to A$
intertwines $B.\mathrm{conj}$ with $x\mapsto \rho(g)^{-1}x\rho(g)$ for
a homomorphism $\rho:G\to A^\times$. Require the algebra hypotheses above
for $S=i(s)$ and $Y=i(p)$.

For each compact $K\subset X$, `CentralizerBoundStatement` gives a single
compact $T\subset H\backslash G$ such that for all $x$ sufficiently close
to $p$ with $i(x)$ commuting with $S$,
$$
   B.\mathrm{conj}(g,x)\in K \quad\Longrightarrow\quad Hg\in T.
$$
Indeed the natural choice of $T$ is the preimage of $r(i(K))$ under the
orbit map followed by $i$. Taking $K$ to contain the support of a test
allows $x$ to vary with the shift while keeping $T$ fixed. Properness
here concerns the orbit of $s$ alone. The statement assumes the
linear realization and does not construct it.
