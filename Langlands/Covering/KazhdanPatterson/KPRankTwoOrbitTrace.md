# Character products on a power fibre

`RankTwoMatching.orbit_fibre` is a pointwise calculation with the lifting relation in `IsKPCharacterLift` and the orbital identity in `KPHeckeIntegralIdentity`. It takes the character and support identities as hypotheses. The test on the cover is anti-genuine.

For a regular element without a root, the assumed support condition makes the covering character vanish and the sum over roots is empty. Otherwise choose a root $x$. Computing the orbital integral downstairs on quotient representatives gives a scalar multiple of the covering orbital integral at $x^*$. One factor of the discriminant enters the character identity. Move the other factor and the covering orbital integral inside the sum over roots $t$.

The ratio of $x^*$ and $t^*$ is in the coefficient group. By anti-genuineness the character of that ratio converts the covering orbital integral at $x^*$ to the one at $t^*$. The identified centralizers allow the same measure to be used in the matching identity at $t$. Finally conjugation invariance puts the linear character inside the linear orbital integral. These operations only use integration against a constant multiplier and equality of integrands.

`integral_transfer` applies `kernel_average` to the product on the cover. Since the field contains a primitive $n$th root of unity, the cardinality used by that average is exactly $n$. The projected test satisfies the anti-genuine law by `average_covariant`. The assumed character covariance and `average_product` give the descended product along every regular orbit. Applying `integral_of_fibres` gives the integral equality with factor $|n|_F^2$ for the pushforward Haar measure, conditional on the torus power formula.
