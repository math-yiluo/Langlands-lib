# Recovering the associated parameter from traces

`StarShapeStatement` supplies the second parameter shape in the
calculation of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
§7.3, pp. 126–127. It also describes the associated parameter before
splitting off any summands in the induction.

Take a good-parity realization `U` of the inducing parameter and
assume the packet table presents its class by block traces. For each
Weil label $b$ choose an L-representation $\rho_b$ of the prescribed
dimension, trivial on the Deligne group. For every occurrence, require
its Weil trace to agree with that of the first factor of the
corresponding block of `U`.

Assuming finite sums of L-representations can be formed in any
enumerated basis (`DirectSumLStatement`), the associated L-representation
of the inducing parameter admits `InitialFamilyShape` with the multiset
`initialStrings`. Each occurrence $(b,n)$ contributes the $n$ twists
of $\rho_b$ by powers of the square root of the Artin norm, with
exponents $n-1-2i$ for $0\leq i<n$. Each summand has Deligne length
one. The conclusion provides one common change of basis for all
elements of the source group. This is a derived comparison between the
trace convention in `PacketTable.Presents` and the matrix convention
in `InitialTensor`.
