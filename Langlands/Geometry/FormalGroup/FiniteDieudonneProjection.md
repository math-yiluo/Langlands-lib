# Stable image projection for a finite Dieudonné module

The Witt-linear endomorphism `vProjection` sends $x$ to the unique $y$ in every image of an iterate of Verschiebung for which $x-y$ is killed by some iterate. It is idempotent and vanishes on Verschiebung torsion. Each projected element is killed by a power of Frobenius.

Use the complementary image and kernel of $V^n$ supplied by the Fitting argument in `FiniteDieudonneFitting`. Replacing a preimage by its projection preserves its $V^n$ image. This proves surjectivity of $V$ on the image when $n$ is positive, while at $n=0$ the accompanying exponent bound makes the whole module zero. Thus each projection has preimages of every order. The relation $F^m V^m=p^m$ gives Frobenius nilpotence there.

For uniqueness, the difference between two such representatives lies in the stable image and is killed by some iterate. Lifting through an iterate beyond stabilization of the kernels gives zero. An additive map commuting with Verschiebung preserves both defining conditions. This proves naturality and applies to both semilinear operators.
