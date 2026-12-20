# The compact augmentation and its kernel

Write $P_n$ for the induced compact relative term and $T$ for `compactTarget`, the restriction of the compact test module to the intermediate pair. The element `compactWord` of $P_n$ is an enveloping algebra coefficient applied to a generator determined by a tuple of compact Lie algebra elements and a type vector. Such elements determine linear maps on $P_n$ by the universal properties of induction, tensor product and exterior power, since the compact tangent quotient map is onto.

The map `compactAug` from $P_0$ to $T$ corresponds under `compactTermEquiv` to the degree-zero cochain given by the canonical generator map into the compact test. By equivariance for the enveloping algebra, the image of a word with coefficient $b$ and vector $v$ is the class of $b\otimes v$ in $T$. These images span $T$, proving surjectivity.

For $X$ in the compact Lie algebra, `compactBoundary_one` computes the degree-one boundary as the relation
$$
 b\,\iota(X)\otimes v - b\otimes \tau(X)v.
$$
The augmentation kills these relations by the balance identity in `CompactEnvelopingInduction`. Conversely, sending $b\otimes v$ to the corresponding word modulo boundaries respects balancing for the entire compact enveloping algebra by `envInduction`, starting from this formula. The resulting linear map out of $T$ composed with `compactAug` is the quotient map on $P_0$, as can be checked on words. This proves `compactExact_zero`.
