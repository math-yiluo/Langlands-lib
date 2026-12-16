# Ordinary and twisted traces on a common series

In the twisted Jacquet expression in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, [Appendix C.2](https://arxiv.org/abs/2410.13504v3), the paired summands disappear on the twisted component. This module derives that calculation from the operators on the successive subquotients in `TwistedExtension.Series`. The measure is left invariant and finite on compact sets.

For an `Exchange`, write $V=L\oplus R$. Each projection onto a summand along the other is equivariant, as is seen by writing a vector as $x+y$ with $x\in L$ and $y\in R$. `Exchange.projection` gives the projection with codomain $R$. The two projections with codomain $V$ are idempotent and add to the identity. The interchange conditions give $P A P=0$ for each of them. `Exchange.vanishes` applies `twistedDistribution_eq_zero_of_offDiagonal` to this pair of idempotents. On the ordinary component the inclusion of $L$ and projection onto $R$ form a short exact sequence, so `Exchange.ordinary` gives the sum of the two ordinary characters.

For a series on $B$ with fixed list $f$ and paired list $p$, `Series.twisted` gives

$$\Theta_{B,A}=\sum_{i<|f|}\Theta_{f_i,A_i}.$$

The companion `Series.ordinary` gives

$$\Theta_B=\sum_{i<|f|}\Theta_{f_i}+\sum_{j<|p|}(\Theta_{L_j}+\Theta_{R_j}).$$

Both proofs induct along the same series. At each step `twistedDistribution_shortExact` applies to the subrepresentation inclusion and quotient map with the restricted and induced operators, or with identities for the ordinary trace. The base case uses that every endomorphism of a zero space is zero. The index sets count occurrences, including both ordinary copies when a pair is isomorphic. The calculation does not require a semisimple ambient representation.
