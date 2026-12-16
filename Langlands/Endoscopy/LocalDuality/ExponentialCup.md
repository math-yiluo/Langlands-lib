# Exponential boundary and the finite Tate pairing

`ExponentialCupStatement` gives the normalization used to compare two
constructions of the local character of a torus. Kottwitz, *Stable trace
formula: cuspidal tempered terms* (1984), Lemma 2.2 and §3.1.2.2, uses the
exponential sequence and local duality for tori. Here the cup product has the
integral dual on the left. The statement isolates the finite group calculation
and takes `Langlands.Tate.NormZeroCocycleStatement` as a premise.

Let a finite group $G$ act on a finite free integral lattice $D$. For a fixed
character $\kappa$ of $D$, `IsExponentialBoundary` requires an additive lift
$L\colon D\to\mathbb C$ through $w\mapsto\exp(2\pi i w)$ and an integral
crossed homomorphism satisfying
$$
b(g)(x)=L(g^{-1}x)-L(x).
$$
The first conclusion asserts existence. On a basis one can take logarithms of
the character values, and invariance gives the integrality of the differences.

The second conclusion concerns any module $A$, two-cocycle $a$ in $A$ and
additive invariant on $H^2(G,A)$ carrying $[a]$ to $1/|G|$ modulo the integers.
Suppose `IsTensorClassMap` identifies the torsion coinvariants of $D$ with
$H^1(G,A\otimes D)$ using $a$. For every representative $z$ of the image of
$\xi$ and every boundary $b$ as above, `HasCupValue` requires a two-cocycle
with value $b(g)(g z(h))$ under tensor contraction. The exponential of its
invariant, for **every** rational representative, must equal the restriction
of $\kappa$ evaluated at $\xi$.

The sign comes from the negative sum in `Langlands.Tate.dualSum`. A lift
$x$ of $\xi$ has zero norm, so
$-\sum_g b(g)(x)=|G|L(x)$. Multiplying by the prescribed invariant of $[a]$
therefore gives $L(x)$ modulo the integers. This explains the formula for the
explicit norm-zero representative. Passage to arbitrary representatives also
requires compatibility of the cup product with coboundaries.
