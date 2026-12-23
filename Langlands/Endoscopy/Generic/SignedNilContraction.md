# Contraction on the signed fixed Lie algebra

`SignedNilContractionStatement` concerns the skew space for the signed adjoint attached to an involution of a finite extension of nonarchimedean normed fields. The base field is proper and has characteristic zero. The linear embedding of the finite dimensional space $T$ identifies it with the entire skew space. The group $H$ acts by conjugation through a homomorphism whose image contains every fixed point of the signed twist.

The matrices with entries of norm at most one pull back to a compact open additive subgroup $L$ of $T$. For every nonzero base scalar $p$ with $p^a\to 0$ and every $x\in L$ whose matrix is nilpotent, a single $g\in H$ satisfies both conditions below.

* $p^{-1}g\cdot x\in L$.
* For every $s\in L$, the coset $g^{-1}\cdot s+L$ contains an element $u$ whose matrix equals $[i(y),i(x)]$ for some $y\in T$.

This is the lattice condition used in `SignedShellStatement`. It is an internal specialization of `Tempered.GradedContractionStatement` and `Tempered.RelativeWeightsStatement` to the signed form. The intended grading comes from a skew $\mathfrak{sl}_2$ triple. The trace pairing supplies the duality needed to lift shifts by commutators.
