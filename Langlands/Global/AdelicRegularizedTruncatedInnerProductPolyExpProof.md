# Regularized inner products of truncated forms are polynomial exponential in `T`

The theorem `Langlands.Global.regularizedTruncatedInnerProductPolyExp` proves
`Langlands.Global.RegularizedTruncatedInnerProductPolyExpStatement`. It gives the
regularized value of `I_P` for the cone `τ̂_P` outside finitely many affine
hyperplanes and a polynomial exponential expression in `T` on the translated
chamber of the statement. [Statement](AdelicRegularizedTruncatedInnerProductPolyExpStatement.md)

Lean reports `propext`, `Classical.choice` and `Quot.sound` as the theorem's axioms.

## Proof

The Lean proof applies `regularizedTruncatedInnerProductPolyExp_of_relative` to
`relativeTruncatedInnerProductPolyExp` and `relativeTruncationRapidDecay`.
The first input is formula (11) on each Levi quotient `M_Q(F) \ M_Q(𝔸)¹`
for a fixed right translate of the forms. The second gives decay estimates for
the relative truncations on Siegel sets. [Formula (11) proof](AdelicRelativeTruncatedInnerProductPolyExpProof.md)
[Rapid decay proof](AdelicRelativeTruncationRapidDecayProof.md)

The reduction takes the maximum of the two thresholds for `T`. It uses the
finite-dimensional space of the Levi pairings to retain their polynomial
exponential dependence on `T` under integration over the compact variable.
For each `Q ⊆ P`, evaluating the split-component integral on its translated
simplicial cone gives a closed form in `ω`. The sum of the closed forms
agrees with the twisted integral on a common convergence region and gives
its regularized value outside the union of the exceptional hyperplanes.
Formula (11) supplies the Levi part of each exponent in `T` and bounds the
degree budget, together with the bounds on the cone integrals and the finite
sums. [Reduction proof](AdelicRegularizedTruncatedInnerProductPolyExpReduction.md)

## Source

E. Lapid, *On Arthur's asymptotic inner product formula of truncated Eisenstein
series*, in *On Certain L-Functions*, Clay Math. Proc. 13 (2011).
Printed pp. 318–319 of §5.1 treat the convergence and continuation of the
integral for one form. Printed p. 320 of §5.2 defines the two-form integral.
Lemma 5 (2) and formula (11) appear on printed p. 321.
