# Weighted weak constant-term identity for wave packets

`weightedPacketIdentity` proves `WeightedPacketIdentityStatement` from
`RationalWeakExpansionTargets`, with exactly the statement's hypotheses. The
proof applies the reduction `weightedPacketIdentity_of_weightedWeakExpansion`
(module `RationalWeakPacketIdentityProof`) to `weightedWeakExpansion`
(module `RationalWeakExpansionProof`), which proves
`WeightedWeakExpansionStatement`.

The reduction integrates the pointwise finite sum over the actual unitary
orbit. It transports each orbit integral by `lowerOrbitMap` and identifies it
with the corresponding lower wave packet for the image of the given character
Haar measure. This is the Bochner integral and source normalization of the
target.

The source is the proof of VI.3.1, printed p. 304: the weighted pointwise
identity obtained there from Proposition V.1.1 and Corollary V.2.3 is
integrated against `ϕ` over the unitary characters, giving the expansion of
`f^w_{ϕ,ψ}` as a sum over Weyl indices of lower wave packets.

J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques,
d'après Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), 235–333.
Registered as `waldspurger-2003-plancherel`, SHA-256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.
