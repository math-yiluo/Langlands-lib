# The first factor of an Arthur block

The multiplicity in [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Corollary 4.4.5](https://arxiv.org/abs/2410.13504v3) counts occurrences with a given first factor across all lengths. On the co-tempered side of the interchange of the two copies of $\mathrm{SL}_2$, the length is the Arthur dimension.

`withoutArthur` replaces the Arthur argument by the identity. Restriction and inflation preserve polynomiality on the remaining group and leave the Weil action unchanged. The same conjugating matrix still works after restriction, giving `withoutArthurClass` on classes.

For a tensor presentation with Arthur dimension $n$, the Arthur matrix at the identity is the identity by the diagonal entry formula at the Weil identity. The tensor calculation with trivial characters now gives $n$ copies of the constituents of the first factor evaluated on the Deligne norm graph. The multiset `baseSupport` removes repetitions **within one class** after this restriction. For `WeilArthurBlock` the first factor on that graph is irreducible. Since $n$ is positive, `WeilArthurBlock.baseSupport_eq` identifies the support with the singleton of its Weil class. This extraction needs no choice of a tensor presentation in its definition.
