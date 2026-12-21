# Rank bounds and relabelling for ordered packet signs

`orderedPacketSigns` proves `OrderedPacketSignsStatement` by applying
`EndoscopicWeyl.Oriented.signStatement` at the ranks of the three packet
indices. For each ordered target \(j\), let \(N_p(j)\) count the Weyl
labels in row \(p\) mapping to \(j\). The identity `Rows.Signs` is
\[
  \sum_p (-1)^{\operatorname{ambient}(p)} N_p(j)
       = (-1)^{\operatorname{endoscopic}(j)}.
\]
For `packetRows` the first exponent counts the ambient blocks and the
second counts the blocks of both factors together.

## Rank bounds

`localFactors` gives additivity of the standard degree on the chosen
ordered factors. Each connected factor has rank at most half its degree,
rounded down. This gives the required inequality for odd special
orthogonal, symplectic and unitary ambient groups.

On an outer even orthogonal component, `Generic.factor_dimension`
and `Outer.minus_dimension_cast` show that the negative key has odd
degree. Indeed the representative lies outside `family.plus`, so its
determinant in \(\mathbf Z/2\mathbf Z\) is nonzero, and twisting
preserves each block dimension. The degrees sum to \(2n\), so both
are odd. The two rounded halves then sum to \(n-1\), as required for the
fixed rank.

On the inner even orthogonal component, `inner_signs` uses the
discriminant product equation. A nontrivial quadratic character cannot
equal the trivial one, as witnessed by evaluation at a Weil element.
Thus a split ambient group has either two split factors of full total
rank or two nonsplit factors. In the latter case both ranks drop by one
since a nonsplit even index has positive half-degree. These are exactly
the two alternatives needed when the ambient type \(D\) flag is set.
In the first case both factor flags are set and their ranks sum to \(n\).
In the second case their ranks sum to \(n-2\). A nonsplit
ambient group must have at least one nonsplit factor, giving the needed
rank inequality there too.

## Passage to ordered cuts

`LeviSubdivision.Rows.Relabel.signs` uses the bijection on ambient
parabolics to reindex the sum and the product of the two ordered factor
bijections to carry the target. The Weyl bijection on each row and its
inverse restrict to the corresponding fibres by compatibility with
the target map. Hence their cardinalities agree. Preservation of both
dimension functions gives equality of the signed coefficients. Applied to
`Y.rows.Relabel (D.packetRows x s)`, this yields the `Y.rows.Signs`
conjunct of `OrderedCuts.Inputs` for any such `Y`.
