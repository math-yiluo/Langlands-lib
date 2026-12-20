# Simultaneous detection of finite and infinite factors

`kpGlobalTestFactors` proves `KPGlobalTestFactorsStatement`. Work in rank $r+1$ over a number field with compact additive adelic quotient. Suppose the ordinary tensor of a smooth compact kernel $g$ at infinity and Schwartz–Bruhat functions at a finite set $V$ of finite places, with integral unit functions elsewhere, satisfies `HasNonzeroCuspidalGlobalTestTrace`.

There is a single `KPLinearIndex` with fixed lines outside $V$, nonzero trace of `kpLinearInfiniteOperator` at $g$ and nonzero distribution on every prescribed test in the local factors of `kpLinearFactors`. Here `kpSchemeTest` pulls the matrix tests back to local group-scheme points.

## Proof

`kpSchemeTest_eq` identifies the tensor with `kpLinearRestrictedTest`. The finite coordinates agree under the matrix chart, and the adelic indicator outside $V$ checks exactly the local subgroup conditions in the restricted product. The identity at infinity uses `infiniteHomeomorph_infinite`.

The isometry `splitComponentL2Equiv` from the positive scalar quotient to the canonical quotient intertwines the integrated actions. Rectangular trace cyclicity preserves trace class and the trace. The split-component description of the cuspidal locus transports the range condition. Thus compression to the canonical cuspidal space has the same nonzero trace.

By `kpLinearCompression_hasSum` some indexed compression has nonzero trace. Apply `kpLinearFactors_trace` to this index. Without fixed lines outside $V$ its trace would vanish. In the product formula each factor must be nonzero, which gives the simultaneous assertions.
