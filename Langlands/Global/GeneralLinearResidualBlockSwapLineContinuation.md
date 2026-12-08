# Meromorphic continuation of the ordinary two-block swap on its spectral line

The source parabolic of \(\mathrm{GL}_{r+t+2}\) has block sizes
\(r+1,t+1\). `blockSwapTargetShape` has sizes \(t+1,r+1\) and the
same total rank. The Weyl point is `blockSwapPoint`, and the line
of source parameters is \(z\lambda_1\) for `lineParameter F r t`.

`exists_meromorphic_blockSwapStandardIntegral` assumes a number field
with compact additive adele quotient and a cuspidal-pair section
`IsSection T T' φ`. It gives a real threshold \(\sigma\) such that at
every standard compact point \(g\) there is a meromorphic function on
\(\mathbb C\) agreeing with the ordinary `blockSwapStandardIntegral`
of the section at \((z\lambda_1,g)\) whenever
\(\operatorname{Re}(z)>\sigma\).

## Proof

The two-block weights obtained from the two shapes each differ
from their corresponding two-level weights by the constant \(-1\).
The block swap replaces the target two-level weight by the
complement of the source weight. Consequently it takes equal-weight
blocks to equal-weight blocks. `isWeylConjugation_of_blockPermutation`
supplies the rational Weyl conjugation for the actual permutation
point.

The target block limit gives the Levi retraction and the dynamic
block decomposition gives the Levi and unipotent multiplication
isomorphism. The ordinary section is automorphic by
`isAutomorphicFunctionOn_of_isSection`. The two-block root
calculation gives nonzero slopes and eventual regularity of
\(\lambda_1\). These are the inputs to
`exists_meromorphic_intertwiningOperator_on_line`.

At \(g\) in the standard compact subgroup the target height is zero,
so its height power in the operator formula is one. The target
unipotent inclusion has the same range as the target inclusion in
`blockSwapStandardIntegral`, since translating its weights by a
constant preserves their ordering. The integral transport for equal
radical ranges identifies the ordinary integrals with the same
source twist.

## Origin

The general meromorphic continuation of intertwining operators is
Bernstein and Lapid, *On the meromorphic continuation of Eisenstein
series*, J. Amer. Math. Soc. 37 (2024), Theorem 2.3 (3), p. 191
(`bernstein-lapid-2024-meromorphic-continuation-eisenstein`).
The proof uses the one-variable restriction of this continuation
and verifies the group-scheme inputs for the two-block swap.
