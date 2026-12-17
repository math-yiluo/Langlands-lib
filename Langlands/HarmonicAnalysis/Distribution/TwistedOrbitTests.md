# Separating equivariant distributions on finitely many orbits

`TwistedOrbitTestsStatement` concerns a continuous action of a locally
compact, sigma-compact nonarchimedean group $G$ on a totally disconnected
locally compact Hausdorff space $X$. Let $\omega:G\to\mathbf C^\times$
be a locally constant character. A distribution is a complex linear
functional on the locally constant compactly supported tests. The action
convention is
$$
 D(f\circ (x\mapsto g x))=\omega(g)D(f).
$$

* `TransitiveCharacterTestStatement` asserts that for a transitive action
  there is a test $f$ such that any distribution with this transformation
  rule vanishing on $f$ is zero.
* `FiniteOrbitCharacterTestsStatement` concerns a closed invariant subset
  $Z$ consisting of finitely many orbits. There is a finite set of tests,
  of cardinality at most the number of orbits in $Z$, separating all the
  distributions transforming by $\omega$ and supported on $Z$. Supported
  means annihilating every test vanishing on $Z$. No finiteness assumption
  is made on the set of orbits outside $Z$.

The motivation is the local orbital quotient for geometric distributions
in C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1 (2016), I.5.1 pp. 119–120, I.5.4 pp. 129–130 and II.2.1
pp. 259–260 (`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
`2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`).
In that application $Z$ is a fiber of the semisimple class map. Finiteness
of the number of rational orbits in the fiber is a geometric hypothesis.

This is a derived version of the open-orbit argument in
`Langlands.HarmonicAnalysis.Distribution.FiniteOrbitSpanning` that allows
a character and requires no choice of nonzero orbital distributions.
In the nonempty transitive case take a compact open subgroup in the
kernel of the character. One of its orbits is compact open by the open
mapping theorem for the action. On that orbit the distribution is
invariant under the subgroup, so `homogeneousIndicatorProportionality`
and decomposition into compact open level sets give determination by
the value on the orbit indicator. Equivariance transports vanishing to
all translates, which cover $X$. For a finite union of orbits, pass to
a relatively open orbit by closed restriction and extension by zero.
A test on that orbit can be extended by zero on $Z$ and then lifted to
$X$. Vanishing on this test leaves support in the closed complement of
the orbit in $Z$, reducing the number of orbits by one.
