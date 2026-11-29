# Equivariant line bundles of invariant effective Cartier divisors

An effective Cartier divisor whose ideal pulls back equally along
the source and target of the Čech relation has an equivariant
ideal line bundle, `Datum.equivariantIdealLineBundle`.

Use the actual module transport along a witness of relatedness.
The identity and composition laws are inherited from the corresponding
laws for relation arrows. For precomposition, the precomposed arrow
and the chosen witness have the same endpoints. The monomorphism
property of the relation identifies the arrows, and the module
precomposition law gives the line-bundle law.

Dualizing that equivariant ideal line bundle gives
`Datum.equivariantCartierLineBundle`, whose underlying line bundle is
the actual divisor line bundle.

This implements the equivariance induced by an invariant divisor in
Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §6.5, proof of
Theorem 1 under condition (a), printed p. 160 (PDF p. 167). The literature
ID is `bosch-lutkebohmert-raynaud-1990-neron-models` and the file SHA-256
is `16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`.
