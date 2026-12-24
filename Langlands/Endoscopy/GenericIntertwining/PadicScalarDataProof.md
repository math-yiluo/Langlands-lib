# Choosing the p-adic arithmetic data

`padicScalarData` proves `PadicScalarDataStatement` for the p-adic case of AGIKMS, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Proposition 1.7.2 and Appendix A.6, Lemma A.6.1. The real and complex cases are separate.

Use `Parameter.normalizedSystem` on the common closure. Projecting the equality in `Parameter.normalizedSystem_eq` identifies both reciprocity and the epsilon system for any compatible normalized choice. Use `Parameter.parameterFrobenius` and apply `exists_reciprocityUnits_eq` at $-1$ for the two Weil elements. `exists_fourierDualMeasures` gives the self-dual measure, both for the original character and, over the larger field, for its trace pullback.

For the quadratic case let $E\subset L$ with $[L:F]=2[E:F]$. The relative index formula and `DeligneHenniart.weilSubgroup_index` give
$$
[W_E:W_L]\,[E:F]=[L:F].
$$
Cancel the positive degree to obtain index two. On an open subgroup of index two the sign is $1$, and on its complement it is $-1$. The index-two product criterion makes this a homomorphism and gives square one. Openness gives continuity at the identity, hence everywhere. The kernel is exactly the subgroup, so index two also rules out the trivial character. `PadicClassical.quadratic_splitting` combines this character and the trace measure over the prescribed field $L$.
