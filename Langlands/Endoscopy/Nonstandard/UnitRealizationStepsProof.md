# The four steps give the characteristic-zero unit realization

This module proves `UnitRealizationReductionStatement` of
[UnitRealizationSteps](UnitRealizationSteps.md) as the theorem
`Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.Realization.unitRealizationReduction`.
It shows that the four statements there (the numerical bounds, the
unramified action, the hyperspecial families and the matched positive
masses) give `PrescribedDiagrams.UnitRealizationStatement` of
[UnitTransferReductionByDiagram](UnitTransferReductionByDiagram.md).

## Cancelling the normalization

The lemma `sum_eq_of_positiveSum_eq` concerns measure families `D` and `E`
with given indices `i₀` and `k₀`. Suppose that for all indices `i` of `D` and
`k` of `E` the discriminant factor of `D.point i` is positive and equal to that
of `E.point k`, and that the positive part of the stabilizer of `D.point i`
has finite positive mass equal to that of `E.point k`. Then
`positiveSum D f = positiveSum E h` implies `D.sum f = E.sum h`. All the terms
of both positive sums carry the same factor $c$, the product of the
discriminant factor and the mass at `i₀`. So the positive sums are $c$ times
the ordinary sums, and $c \neq 0$ because the factor is positive and the
mass is neither zero nor infinite.

## The reduction

Given the four statements and a rank bound $n$, take for $N$ the maximum of
the four bounds. For a field with residue characteristic $p > N$ and a triple
as in the target:

1. The bounds statement gives the four numerical conclusions of the target,
   among them `GoodPrime` for `T.j` at $p$ (part of
   `GoodResidueCharacteristic`).
2. The unramified action statement, applied to the two integral models, gives
   $\Gamma$, the common action, the full Levi pair `M`, the quotient `π`, the
   identification `φ` of the separable closure with $K$, the frame `e`, and the
   bijection `j` of regular parameters.
3. The hyperspecial family statement, applied to `A` with the subset of
   `M.levi₁` and the frame `e`, and to `B` with the subset of `M.levi₂` and
   the frame `e.trans (realPush T.j)`, gives unramified families `U` and `W`
   and the identification of their positive stable values with positive sums.
   Its hypotheses of quasi-splitness and of a rational chamber are the fields
   `first`, `second`, `chamber₁` and `chamber₂` of the triple.
4. Over the separable closure, which has characteristic zero, every natural
   number other than zero is a unit. With `DiagramCartanProof.toralUnits` and the finiteness
   of the Weyl groups (`Langlands.Ngo.finite_weylGroup`) this gives
   `ParameterUnits T.j` there. Then `pairedLocalMeasures` gives measure
   systems `m` and `k` with `PairedAt` at every pair `b`, `j b`.

The witnesses of the target are `U.withMeasures m` and `W.withMeasures k`,
which are unramified because `U` and `W` are. For the implication from
`FullLeviIdentity`, take a regular `X` with nonempty stable classes and
matched measure families `D` and `E`. Let `b` be the parameter of `X`; its
image `j b` is the parameter of `T.toLeviTriple.lieMap X`.
`PairedAt.positiveStable` gives a positive $a$ for which both positive stable
values are $a$ times the stable values, and `FullLeviIdentity` equates the
stable values. With the third step on both sides this gives
`positiveSum D f = positiveSum E h`. The classes are nonempty, so the covering
property of the representatives gives indices `i₀` and `k₀`, and the matched
positive statement with `sum_eq_of_positiveSum_eq` gives `D.sum f = E.sum h`.
