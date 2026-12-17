# Coordinate tests for the stabilizer at the identity

These lemmas give a coordinate argument for the split case of the
centralizer formula in Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §1.4, pp. 12–13. They apply over any commutative test algebra $A$
over the ground field $k$. Write $i:T\to G$ for the torus inclusion of
the pinning and $C=k[G]$. We use weights for conjugation by $T$.

## Root coordinates

Suppose $g\in G(A)$ fixes $di(\xi)$. The representing point of $\xi$
on dual numbers maps to a point commuting with the constant lift of
$g$. For a coordinate $z\in C$ of root weight $\alpha$, the weight
identity therefore gives
$$
z(g)=\alpha(\xi)\,z(g)
\quad\text{in } A[\epsilon]/(\epsilon^2).
$$
Here $\alpha(\xi)$ denotes the value of the character on the
dual-number point. Its $\epsilon$ coefficient is $x(\ell_\alpha)$ by
`IsToralTangent`. Each such coefficient divides the value of the full
root product, hence is a unit when that product is a unit (`root_unit`).
Taking the $\epsilon$ coefficient in the identity gives $z(g)=0$
(`root_coordinate_zero`).

## Agreement to every order

Let $J$ be the augmentation ideal of $C$. A function of nonzero weight
vanishes at the identity. If its weight is also outside the roots, its
image in $J/J^2$ vanishes. Indeed `cotangentLieSupport` and the root
datum of the pinning identify the nonzero weights occurring there with
the roots. This proves `mem_sq`.

In `difference_mem_pow` two algebra maps $f,g:C\to A$ take $J$ into an
ideal $I$ of $A$ and agree on the zero and root weight spaces. Induct on
$n$ to show $f(z)-g(z)\in I^n$ for every $z$. The case $n=0$ is
automatic. The weight decomposition reduces the induction step to one
weight at a time. For the remaining weights `mem_sq` reduces the claim
to products $ab$ with $a,b\in J$. Now
$$
f(ab)-g(ab)=(f(a)-g(a))f(b)+(f(b)-g(b))g(a)
$$
belongs to $I^{n+1}$ by the induction hypothesis and the images of $J$.

## Separation after extending coefficients

`tensor_separated` takes a Noetherian domain $D$ over $k$ and a proper
ideal $\mathfrak m$ of $D$. The intersection of the powers of its
extension to $A\otimes_k D$ is zero. Interchange the factors. The
$D$-module $D\otimes_k A$ is free by base change, so a nonzero element
is detected by a $D$-linear functional. Every such functional takes
the extended $n$th power into $\mathfrak m^n$, by linearity on sums of
scalar multiples. Krull's intersection theorem in $D$ forces the
functional to vanish on the intersection. This argument allows both
nilpotents and infinitely many generators in $A$.
