# A matrix bound for the outer automorphism group

The factor $|\mathrm{Out}_G(H)|^{-1}$ occurs in Arthur, *The Endoscopic Classification of Representations* (2013), printed pp. 131 and 135, (3.2.4), and Kottwitz–Shelstad, *Foundations of Twisted Endoscopy* (1999), pp. 114–115. Use the image of (2.1.8) on p. 19 of the latter, realized by [D.Out](../../Endoscopy/Data/Basic.md), the group of self-equivalences modulo those inducing inner automorphisms of the endoscopic dual.

For a subgroup $H_*\subset\mathrm{GL}_n(\mathbb C)$, `HasDiagonalCartan` asks for a simultaneously diagonalizable subgroup $T\subset H_*$ with two properties.

* Every element of the matrix normalizer of $H_*$ can be multiplied on the left by an element of $H_*$ so that it normalizes $T$.
* A matrix normalizing $H_*$ and centralizing $T$ acts on $H_*$ through an inner automorphism.

These are the properties used from conjugacy of maximal tori and rigidity up to inner automorphism for a connected reductive group. The condition is phrased on the subgroup alone. It involves neither a choice of automorphism representatives for an endoscopic datum nor any cardinality.

`OuterFiniteStatement` asserts that if $H_*=\widehat H$ has these properties, the group `D.Out` is finite and has order at most $n^n$, where $n$ is the degree of the ambient matrix realization. The bound is an auxiliary matrix estimate. Its origin is the finite number of ways that a normalizer can act on diagonal entries. After diagonalizing $T$, each row of an invertible normalizing matrix has a nonzero entry, whose column specifies which original diagonal entry occurs in that row after conjugation. The bound allows repeated weights and gives one in degree zero.
