# The normalizing product relative to the inducing characters

Let \(\pi\) be an irreducible unitary representation of the full
diagonal Levi for the complete flag of \(\mathrm{GL}_n(K)\), where
\(K=\mathbb R\) or \(\mathbb C\). Take characters \(\delta_i\) that give
its action as in `HasDiagonalCharacters`. Such data are supplied by
`glReal_diagonalCharacters` and `glComplex_diagonalCharacters`. Fix
a nonzero real additive parameter \(a\) and a permutation \(p\).

`realDiagonalProduct` and `complexDiagonalProduct` take **additional**
twists \(u_i\) of these full characters. The scalar is
\[
  \prod_{i<j,\ p(j)<p(i)}
    \gamma_A(u_i-u_j,\delta_i\delta_j^{-1},\psi_a),
\]
with the self-dual scale and the trace convention over the complex
field. The modified gamma factor is the epsilon times the ratio of
entire denominators in `ArchimedeanDiagonalFactors`. This is the
character calculation for the normalization in AGIKMS v3 §1.7,
pp. 24–25, in the setting of Theorem 1.8.1, p. 27.

Write \(t\) for `phaseParameter` and \(z\) for the parameter in the
smooth model induced from the zero Levi. The extra twist is the vector
of entry coordinates of \(z-t\), so it vanishes at the evaluation
point \(t\). The theorems `glReal_diagonalProduct` and
`glComplex_diagonalProduct` identify the displayed product with the
compact entry product at the coordinates of \(z\). To see this,
restrict the characters along `entryPhase`, keeping the given parity
or weight and setting the radial exponent to zero. The zero Levi has
unit diagonal entries, so this gives its coefficient action. Each
full quotient factor translates by the difference of the original
exponents. By `ArchimedeanDiagonalAction` these are precisely the
coordinates of \(t\), which cancel the subtraction in the twist.

Under `FlagPair.Returns`, allowing the ordinary or twisted action,
`glReal_diagonalValue` and `glComplex_diagonalValue` give the unique
operator satisfying both the upper Whittaker comparison and the
regular value criterion with this product and the self-dual entry
measure. The proof rewrites the whole scalar function and uses the
compact `EntryValue` theorems. Thus the same operator serves for all
matching integral data, and `UpperComparison.equation` applies to
entire source and target Jacquet families for the same upper cell.
