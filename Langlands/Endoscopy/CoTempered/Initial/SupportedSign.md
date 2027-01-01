# Signs on the support of rank-one induction

`InitialOnSupport.sign` computes the same-type character comparison in
[`InitialBranchOnSupportStatement`](../InitialBranchOnSupport.md).
This is the finite calculation in AGIKMS, Lemma 7.2.2(3) and §7.3,
pp. 123–124 and 128–129. It uses the inducing and ambient occurrences
of a single Jacquet table.

## Which lines are needed

`Lines.zero` gives the highest derivative at zero, the multiplicity
comparison through duality and pair restriction. `Lines.gaps` gives
commutation with induction and the rank-one rule with splitting at a
constituent. A gap has positive even multiplicity at length one and
height zero.

The lemma `rules` combines these hypotheses with the table criterion,
full coefficients and duality at lengths at least two. For the inducing
row `recover` then applies
[`initialRecoveryOnSupport`](../InitialRecoveryProof.md) to compute the
standard segments and the residual parameter.

For an odd marked length the intermediate parameter adds two length-one
blocks on the marked line. On every line already containing length one,
this preserves both parity of the multiplicity at one and the set of
lengths. Thus `gap_before_pair` carries a gap on such a line back to
the original parameter. A new length-one class requires `Lines.zero`
on the marked line. If it forms a gap, positivity of block lengths and
height zero imply the entire line was absent by `gap_empty`. Only then
is the extra `Lines.gaps` hypothesis used. `oddIntermediate` supplies
oddness of all lengths on lines containing one. The lemma `intermediate`
applies the same recovery theorem and reads the sign at the surviving
length-one block, with negation for even multiplicity.

## Comparing the marked values

`pairRules` takes the full coefficient at multiplicity two from the top
derivative rule. At multiplicity three with vanishing top derivative,
`tableThree` invokes the preceding derivative rule. This gives the
coefficient $2!=2$ and replaces the added pair by one of length $d-2$,
with the old generator values preserved. The lemma `residual` uses
injectivity of table codes and the trace catalog to identify the residual
value with the table generator at length one.

The proof of `sign` uses the marked ambient occurrence as the chosen
summand. For odd length, removing pairs of segments preserves the residual
representation. If the marked line was absent, `EmptyLine.comparison`
computes the quotient directly. In the other cases the chosen summand
formula `initialSign_eq` applies. Where it requires a nonzero prefix,
`initialPeel` supplies the pair calculation for odd length and the
opposite embedding gives `HalfEmbedding.prefix` for even length.
For odd length `checkResidual` identifies the denominator by the pair
rules, transport and the calculation at the intermediate parameter.
The result is the ambient value for even length and the ambient value
divided by the residual value for odd length.
