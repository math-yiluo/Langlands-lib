# Weyl orbits for division units

`DivisionWeylTorus` uses the centralizer of a regular unit in a finite-dimensional
central division algebra `D` over a field `F`. Its rational Weyl group is the
normalizer of the centralizer modulo the centralizer. If a regular element `t`
belongs to this torus `T`, the two commutative centralizers of `t` and of a
regular generator of `T` contain one another. Thus the centralizer of `t` is `T`.

The Weyl map `DivisionWeylTorus.orbitMap` sends `(T x, t)` to `x⁻¹ t x` for `t`
regular. Its image is the set of regular units whose centralizer is conjugate
to `T`. Over a point `g` in the image, the projection to `t` is a bijection
between the fiber and the conjugates of `g` in `T`. Conjugators for a fixed `t`
differ by left multiplication by its centralizer, so they determine a unique
left coset. Applying `centralizerNormalizerOrbitEquiv` at a regular point of
`T` gives the cardinality of this fiber as the rational Weyl order. When `F`
is a characteristic-zero nonarchimedean local field and `D` has its module
topology, the matched torus in the split group gives finiteness of this order.

## Source

Deligne–Kazhdan–Vignéras, *Représentations des algèbres centrales simples
p-adiques* (1984), A.3, printed pp. 55–56, describes the ordinary Weyl formula
with the order of the rational normalizer quotient in its denominator. The
fiber calculation derives that multiplicity for division units.
