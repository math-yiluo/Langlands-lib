# Compact symmetry and convolution powers on products

The local condition `KPArchRadial.HasCompactPowers μ f` combines a scaled
power family for `μ` with `HasCompactSymmetry (f 1)`. Index one corresponds
to two convolution factors. This is the member for which the product
construction needs the smoothing property.

The lemma `exists_pullback_scale` compares Haar normalizations under a
topological group isomorphism. It applies the power comparison for proper
surjective homomorphisms with trivial twist, then identifies the two
recursions for convolution powers. The positive multiplier on the scale
is independent of the family. Pullback therefore preserves the local
condition, as does multiplying every member by a fixed positive constant.

`HasCompactPowers.tensor` takes a finite product with right and inversion
invariant local Haar measures. Uniqueness of the Borel measurable structure
allows the use of the product measure. The scaled tensor identity supplies
the power law, and the product symmetry gives smoothing by integrability of
the member at index one. `KPTraceCoverData.coverPowers_of_compact` specializes
this argument to the local covers at all infinite places, using the Haar
invariance properties of those covers. This construction allows different
compact symmetry data at real and complex places.
