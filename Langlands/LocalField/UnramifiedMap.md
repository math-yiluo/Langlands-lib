# Local field maps preserving normalized valuations

`UnramifiedMap K L` bundles a homomorphism of nonarchimedean local fields with preservation of their normalized multiplicative valuations. Such maps compose. Surjectivity of the normalized valuation on the source allows every target valuation ball to be tested by a ball with the same radius on the source. This gives continuity. With the compatible normed field structure on the base, local compactness of the target as a topological vector space gives finite dimension by Riesz's theorem.

The induced map of integer rings is `integerMap`. Continuity gives a valuative extension, and the valuation identity gives ramification factor one. Thus `UnramifiedIntegerAlgebraProof` gives finiteness, freeness and étaleness. The generic fibre isomorphism of `UnramifiedIntegerGenericFibre` composed with tensor symmetry gives `genericEquiv` from $\mathcal O_L\otimes_{\mathcal O_K}K$ to $L$, taking $x\otimes y$ to $f(y)x$.
