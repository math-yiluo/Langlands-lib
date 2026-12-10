# Norm and multiplier on the real similitude slice

Suppose a homomorphism \(f:G\to H\) from a rational similitude group scheme
pulls a character \(\chi\) of \(H\) back to the multiplier of \(G\). The map
`sliceMapOfCharacter` is a continuous homomorphism from the slice of \(G\)
to the kernel of \(h\mapsto|\chi(h)|_{\mathbb A}\) on \(H(\mathbb A)\).
It uses `characterNormOneSliceEquiv` to identify the slice with the source
character norm kernel, and `mapCharacterNormOne` to restrict the adelic map.

The map on rational slice points is \(f\) on rational scheme points followed by
the rational diagonal. Openness of the full adelic homomorphism implies
openness of the slice map. If the full homomorphism meets every rational
left coset, the slice map meets every left coset of the rational subgroup in
the target character norm kernel.

Let \(B\) be a finite-dimensional simple \(\mathbb Q\)-algebra and let \(\sigma\)
be an involution of the second kind. `rationalNormMultiplierSliceMap` applies
this construction to the reduced norm and multiplier for \(\sigma\).
`rationalTwistNormMultiplierSliceMap` applies it to the twist by a
\(\sigma\)-symmetric unit. Both maps have the same target, the kernel of the
common multiplier character norm.
