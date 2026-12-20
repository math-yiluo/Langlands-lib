# Torsion stabilizers on integral cosets

`Langlands.Ngo.Counting.CosetStabilizerStatement` isolates a sufficient
condition for the torsion of stabilizers used in passing from twisted
objects to cohomology in Ngô, *Le lemme fondamental pour les algèbres de
Lie*, §8.2, p. 144. It treats an abstract set with an equivariant map to
the ambient cosets, so the criterion does not require a scheme structure
on this set.

Let $F$ be a nonarchimedean local field. Identify the completion of its
maximal unramified extension with a valued extension $E$ by an
$F$-isomorphism preserving and reflecting integrality. Choose a geometric
Frobenius lift and an automorphism of $E$ intertwined with it under this
identification.

Let $f:T\hookrightarrow G$ be a closed immersion of affine groups locally
of finite type over $F$, with smooth integral models $M,N$ having
geometrically connected fibres. Let $\kappa:T(E)\to P$ be a surjective
homomorphism trivial on $M(\mathcal O_E)$. Assume $P$ acts on a set $X$
and there is a map $D:X\to G(E)/N(\mathcal O_E)$ satisfying
$$
D(\kappa(a)m)=f(a)D(m).
$$
Then each element of each $P$-stabilizer in $X$ has finite order. The
statement allows $D$ to have nontrivial fibres and makes no finiteness
assertion about the stabilizer itself.
