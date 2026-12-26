# The two stable factors in the twisted standard trace

`MixedHeadTransferStatement` isolates the principal transfer calculation in the proof of AGIKMS, arXiv 2410.13504v3, §7.6, Lemma 7.6.1. The exact sequence there has the diagonal term as kernel, the standard module as middle term and the mixed term as quotient. In an ordered endoscopic splitting this operation affects one factor. The other factor contributes a common stable value.

`MixedHead.PrincipalSequence` places the three representations on the quotient's GL group by a Haar-preserving topological group isomorphism. It specifies an admissible middle term, an exact sequence, an irreducible kernel with a unique Whittaker functional up to scalar, a nongeneric quotient and normalized twists. The kernel operator is the given principal extension, and the quotient extension satisfies Arthur descent. `PrincipalSequence.trace` evaluates the twisted distribution of the middle term.

`ProductTests` uses two ordered pairs of connected tests. The Boolean `n` selects the changing side (`true` for negative). On this side the first connected test matches a GL test and the second matches its transport along the isomorphism. The opposite keys agree, and their tests match a common principal test. `stable` expresses the connected distribution in key coordinates.

Assuming `MixedKernelStatement` and ECR1 at these three keys, the middle trace times the opposite stable value equals the **sum** of the two ordered endoscopic values. The existence of the sequence and matching data is a hypothesis. The statement does not assert a descent formula for tests on the full group.
