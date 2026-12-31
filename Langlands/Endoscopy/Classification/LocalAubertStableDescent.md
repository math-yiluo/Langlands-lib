# Principal orbital sums on the stable quotient

The matching equations of AGIKMS §1.6 (pp. 21–22) enter the co-tempered
argument of §5.4 through both principal and ordered transfer. This module
gives an internal way to compare their readings on one stable quotient
in the change of endoscopic twists. It uses the principal chart from
`LocalReferenceImage` and the finite symmetry criterion from
`LocalReferenceSymmetry`.

## Descent from the zero source

Fix a principal chart \(Z\) for a factor at the original choice. Suppose the
restriction of its target to the connected subgroup at the packet key is a
linear map \(T\). Let \(S\) be any row of a presentation of the same principal
matching predicate. Write \(S_{\rm st}\) for its sum of stable orbital
integrals and \(S_{\rm GL}\) for its weighted source sum.

For \(t\) in the intersection of the kernels of the chart's stable orbital
forms, all regular matching equations hold with source test zero.
The chart and the presentation therefore give
\[
 S_{\rm st}(Tt) = S_{\rm GL}(Z.\mathrm{source}(0)) = S_{\rm st}(T0) = 0 .
\]
The middle equality uses the matching at \(t=0\) as well. This avoids
any linearity assumption on `Z.source`. `Side.TwistRows.kernel_le` proves
the kernel inclusion. `descended` applies the quotient lift to the partner
of every changed principal row. This constructs the principal evaluations
in `StableValues` without requiring an identification of the two index sets.

## One projected class for all rows

Let \(G\) be the finite group of automorphisms at the top datum of the chart.
For a linear transport \(U\) from connected tests at the changed key to the
stable test space, `averageClass` sends \(h\) to
\[
 y(h) = |G|^{-1}\sum_{\sigma\in G}\sigma[Uh].
\]
Under `RestrictionSymmetry` this fixed class satisfies the local restriction
conditions. `averagedGenerators` also takes the local projection criterion,
which allows subsequent lifting to a matching principal preimage.

For each compact open indicator \(h\), changed principal row \(R\) and
\(\sigma\in G\), the geometric input is a test representing \(\sigma[Uh]\)
on which the partner's stable sum, multiplied by the given row ratio,
equals the stable sum of \(R\) on \(h\). Representatives may depend on the
row. Descent shows that the corresponding linear form on the quotient has
the same value on every term of the average, so it has that value on
\(y(h)\). The ordered distributions are the chart's ordered readings
composed with `averageClass`. They use exactly the same \(y(h)\).

`StableValues.onIndicators` now supplies the generators for
`TwistProjection.ofIndicators`. The geometric comparisons for the source
coset and the ordered product rectangles are still needed in that construction.
