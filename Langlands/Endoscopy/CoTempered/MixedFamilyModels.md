# Opposite induction for the mixed block with a residual factor

In the setting of AGIKMS, Proposition 4.5.2 and Corollary 4.5.3, one needs
the ordered two-block model after adjoining the remaining tempered factors.
`rightModel` places the residual representation on the right in the original
induction and transports the total rank. `standardFamily` and `originalFamily`
give the standard quotient property of the middle term and the original exact
sequence for the centered segment data, using `MixedRight`. This construction
requires positive residual rank.

`presentedFamily` and `dualFamily` assume `TerminalProductStatement` and
apply the ordinary terminal comparison in reversed order. The target is the
actual zero-parameter `pairModel` with the residual dual on the left, via
`pairModelZeroEquiv`. `degreeFamily` computes the support degree by adding
the degrees of the individual factors and one for the intervening cut.
Positivity of both cuspidal lengths justifies this calculation with natural
subtraction.

`familyModels` deduces the two comparisons in that degree from an isolated
exact sequence, comparisons in both directions with cuspidal presentations
for the middle and residual terms, and a forward comparison for the isolated
submodule. The support for that submodule follows by inclusion. The reverse
degree of the middle term is computed separately. These are comparisons of
ordinary representations. They do not identify the twisted operators.
