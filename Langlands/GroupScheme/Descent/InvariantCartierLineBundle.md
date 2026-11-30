# Equivariant line bundles of invariant effective Cartier divisors

Let `p : S → B` be flat, let `G` be a group scheme over `S`, and let `D`
be a descent datum for `G` along `p`. The Čech relation of `D` is the
scheme equivalence relation `D.schemeEquivalenceRelation` on `G`, with
endpoint maps `D.source` and `D.target` on the relation scheme. Let `Z` be
an effective Cartier divisor on `G` whose ideal satisfies
`Z.ideal.comap D.source = Z.ideal.comap D.target`.

`Datum.equivariantIdealLineBundle` is an equivariant line bundle for this
relation whose underlying line bundle is the ideal line bundle of `Z`.
Its transport between two related test points is
`Datum.idealTransportAlongArrow` along a chosen relation arrow joining
them. The identity and composition laws are
`Datum.idealTransportAlongArrow_self` and
`Datum.idealTransportAlongArrow_trans`. For precomposition, the
precomposed arrow and the arrow chosen for the precomposed points have
the same endpoints. Relation arrows with the same endpoints are equal,
so `Datum.idealTransportAlongArrow_precompose` gives the law.

`Datum.equivariantCartierLineBundle` is the dual of
`Datum.equivariantIdealLineBundle`.
`Datum.equivariantCartierLineBundle_bundle` states that its underlying
line bundle is the line bundle `Z.lineBundle` of the divisor, by
definition.

This implements the equivariance induced by an invariant divisor in
Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §6.5, proof of
Theorem 1 under condition (a), printed p. 160 (PDF p. 167). The literature
ID is `bosch-lutkebohmert-raynaud-1990-neron-models` and the file SHA-256
is `16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`.
