# The first Chern class from the derived tensor unit

The hyperplane class in the proof of Ngô, Proposition 7.5.1 (§7.5, printed
p. 122), is used for cup product. To express such a class as an arrow from
the tensor unit with the Tate twist retained, `DerivedChern.chern` combines
the coefficient comparison of `RationalChern` and the distinguished
generator of `ChernSource`.

Fix a prime ℓ and a scheme $X$ on which `ProEtaleKummer.sequence X ℓ` is
short exact. The inverse of `tateTwistDerivedZeroIso` identifies the
derived unit with the module unit in degree zero. Apply the map induced by
the generator to reach the degree-zero complex of the free module on the
constant integers, then apply the rational Kummer class of the line bundle.
This gives an arrow
$$
  c_X(L):\mathbf 1_X\longrightarrow\overline{\mathbf Q}_{\ell,X}(1)[2].
$$

`DerivedChernStatement` asserts additivity for tensor products. It also
asserts that, for $g:X\to Y$ with $Y$ over a field in which ℓ is nonzero
and both Kummer sequences short exact, the image of $c_Y(L)$ under left
derived pullback is $c_X(g^*L)$ under the specified identifications.
These are the derived unit isomorphism on the source and the shifted Tate
pullback isomorphism on the target. This formulation is an auxiliary
comparison in the ambient derived category of pro-étale module objects.
