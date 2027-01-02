# Descending the adjoint of a fixed class

`endoscopicTwist` proves `EndoscopicTwistStatement`. The construction uses
the contracted product of Mœglin and Waldspurger, vol. 1, I.1.7, p. 11.

Choose a representative $(g,e)$ of the fixed point $x$. By `IsInduced`,
conjugation by $g$ on geometric points is the adjoint at $x$. Thus all
representatives give the same conjugation on points. Smoothness gives a
reduced source, and the affine target is separated. Over the algebraically
closed field, `hom_ext_rationalPoints` promotes this equality to equality
of the inner automorphisms of the group scheme. In particular the Galois
translate of the representative gives the very same automorphism.

`fixed_inner` uses compatibility of the inner automorphism with pullback of
a section and transport by the canonical descent isomorphism. Coefficient
conjugation agrees with this transport. Consequently the geometric inner
automorphism satisfies the descent square. `Descent.GaloisHom.iso` descends
it to the ground field, and uniqueness for homomorphisms gives uniqueness
for automorphisms by comparison on the chosen representative.

The left chart is equivariant because its origin is fixed. The restriction
construction of `EndoscopicFixedProof` supplies a rational twisted space.
For any such restriction, scalar extension carries its adjoint and the point
action of the descended automorphism to the same map on extended points.
Injectivity of extension follows by comparison with coefficient points and
proves the asserted rational equality.
