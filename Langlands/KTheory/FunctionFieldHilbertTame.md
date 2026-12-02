# The tame formula for the local Hilbert factors of a function field

Let `F` be a function field over a finite field `k`, with its given compatible
structures over `k` and `RatFunc k`, containing a primitive `n`-th root of unity
for a positive `n`, and let `a, b` be units of `F`. The theorem
`functionFieldHilbert_tame` has two parts.

1. At every place `v : AlgebraicCurve.Place k F`, with residue field of cardinality
   `q`, the reduction of the local factor `curvePlaceHilbertSymbol hζ v a b`,
   carried to the completion by `rootsOfUnityEquivOfPrimitiveRoots` and reduced by
   `rootsOfUnityReduction`, is the inverse of the tame symbol
   `curvePlaceTameSymbol v a b` raised to the power `(q - 1) / n`. The equality is
   written in the residue field of the completion through
   `curvePlaceValuativeResidueEquiv`.
2. The local factors have finite multiplicative support in `v`.

## Proof

At a place `v`, the local symbol `curvePlaceHilbertSymbol hζ v a b` is carried
to the completion, where it is the arithmetic Hilbert symbol of the completed
units. The tame formula `hilbertNormResidue_tame` of
`Langlands.KTheory.HilbertNormResidueTameProof` writes that symbol as
`tameResiduePower` of the inverse tame symbol of the completed units, and
`rootsOfUnityReduction_tameResiduePower` computes its reduction as the inverse
residue raised to `(q - 1) / n`. The completion comparison
`curvePlaceTameSymbol_completion` transports the tame symbol back to the residue
field of `v`, and `curvePlaceValuativeResidue_natCard` identifies the two residue
cardinalities.

If the tame symbol at `v` is one, the formula gives trivial reduction for the
Hilbert value. Reduction on the `n`-th roots of unity is injective since `n` is
prime to the residue characteristic (`rootsOfUnityReduction_injective`). The
support of the Hilbert symbols is therefore contained in the finite support of the
tame symbols (`curvePlaceTameSymbol_support_finite`).

Sources: Milnor, *Introduction to Algebraic K-Theory* (1971), Lemma 11.5, printed
p. 98, for the tame symbol, and Remarks 15.9–15.10, printed pp. 151–152, for the
construction of the local norm residue symbol
(`milnor-1971-introduction-algebraic-k-theory`); Neukirch, *Algebraic Number
Theory* (1999), Ch. V, Proposition (3.4), printed p. 335, with its proof on printed
p. 336, for the explicit tame formula `(a, b) = ω((-1)^(αβ) b^α / a^β)^((q-1)/n)`,
whose quotient is the inverse of Milnor's signed quotient
(`neukirch-1999-algebraic-number-theory`).
