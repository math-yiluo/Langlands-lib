# Detecting regularity along norms of local cocharacters

In Arthur, *A stable trace formula III*, §8, Lemma 8.1 and the use of
regular points after (8.7), pp. 118 and 122–123, the vanishing argument
runs on the regular locus of a torus. The following auxiliary result
explains an open density condition for such arguments. For example, on a
torus split by $E/K$, evaluating a root on the norm of a cocharacter at
$x\in E^\times$ gives a product of conjugates of $x$ raised to the
pairings of the root with the conjugate cocharacters. A nonzero root can
be tested on a cocharacter with nonzero pairing.

Let $K\to E$ be an extension of fields of characteristic zero, with the
finite group $G$ of $K$-automorphisms of $E$. The base is a $T_1$ space
with zero a nonisolated point. The upper field is a $T_1$ topological
field and the scalar action of $K$ on $E$ is continuous. For integers
$n_\sigma$ define `TorusNorm.monomial` by

$$m_n(x)=\prod_{\sigma\in G}\sigma(x)^{n_\sigma}.$$

`RegularNormCharactersStatement` first asserts that, for $n\ne 0$, every
neighborhood of one in $E^\times$ contains $x$ with $m_n(x)\ne 1$.
Indeed, along the lines $1+t a$ with $t\in K$, an identity near one
would imply a linear relation between distinct automorphisms by comparing
the first-degree terms after clearing denominators.

Now let $T$ be a topological abelian group written additively, with a
finite family of continuous characters $\chi_i:T\to E^\times$. Assume
for each $i$ a map $f_i:E^\times\to T$, continuous at one and sending one
to zero, such that $\chi_i\circ f_i=m_{n_i}$ with $n_i\ne 0$. Then
`TorusNorm.regular`, the set where every character differs from the
identity, is open, dense and stable under negation. The hypotheses specify
only those restrictions of the characters. The statement does not require
a realization of $T$ as the points of a fixed algebraic torus.
