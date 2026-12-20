# Top derivatives on a packet table

This construction relates the normalized Jacquet multiplicities of Definition C.2.1 to the top derivative of Theorem C.4.3 in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3. It specializes the derivative criterion to tempered occurrences of good parity with a common packet table and block labeling.

## Ranks of the iterates

`tableFiber` places each irreducible class in the summand of `TableIrr` indexed by its group. Fix the cuspidal label $\rho$ and length $d$. The relation `TableJacquetData.Reaches` starts at the source group and follows $n$ successive entries of the Levi table, each with general linear rank the rank of $\rho$. It ignores multiplicities and the particular irreducible classes.

`Actual.reaches` proves that a nonzero coefficient of the $n$th power of the Jacquet operator on a basis vector can occur only at such an endpoint. For the induction step, expand the preceding vector as the finite sum of its singletons. A nonzero sum has a nonzero summand. The intermediate label belongs to the preceding support, and an absent Levi at the last step would force its contribution to be zero by `Actual`. For zero iterations the identity operator gives the base case.

`Actual.derivativeRank` deduces `DerivativeRank` if all paths of length $n$ from the source end at the specified target and every coefficient is divisible by $n!$ when $n>1$. For $n=0,1$ divisibility is automatic. The result neither requires that a path exist nor infers nonvanishing from one.

## Shortening and packet characters

`TableShortening` specifies the shortened tempered key of good parity, a `JordanShortening`, and agreement of its two occurrence labelings with the table. It allows repeated labels and collisions after shortening. Injectivity of the table code gives multiplicity freeness on the smaller packet. The equivalences between label equality and isomorphism in `JordanShortening` give equality of the corresponding generators on each side. Consequently `TableOcc.gen` recovers the actual pairing at every occurrence, independently of its choice of a representative.

`top` uses those evaluations, the actual two group fibers and the smaller packet occurrences to construct `JacquetSpectrum.Top` from `DerivativeRank` and `TopPacketDerivative`. The order is the multiset count of $(\rho,d)$ in the source. `topOfSupported` obtains the rank from the Levi calculation above and the packet comparison by `TopPacketDerivative.of_supported`. Its remaining hypotheses include the actual multiplicity interpretation, the specified endpoints, factorial divisibility for repeated cuts, injectivity of source pairings, bijectivity of target pairings, independence of target characters, the identity on allowed tests and the determinant comparison for a full even orthogonal target. These hypotheses separate the table calculation from the character identities and parabolic geometry needed in applications.
