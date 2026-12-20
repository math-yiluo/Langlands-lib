# Coordinates on a complete disc with perfect residue field

`Langlands.CommutativeAlgebra.PerfectDiscStatement` concerns a complete
discrete valuation ring \(R\) of prime characteristic \(p\) with perfect
residue field \(K\). Each uniformizer \(\pi\) determines a unique ring
isomorphism \(e:K[[X]]\to R\) taking \(X\) to \(\pi\) and inducing the
identity on residue fields.

The assertion includes compatibility with smaller coefficient fields and
with changes of the residue field identification. Given a field \(k\)
perfect for the \(p\)-power map and a ring map \(\iota:k\to K\), any ring
map \(k[[X]]\to R\) taking \(X\) to \(\pi\) and reducing on constants
to \(\iota\) is coefficientwise application of \(\iota\) followed by \(e\).
No continuity hypothesis is needed.

This is an internal consequence of
`Stacks.EppTheorem.exists_powerSeriesRingEquiv_of_irreducible`,
perfectness and `powerSeries_hom_ext`. The relative clause is useful for
identifying both the base field embedding and the Frobenius action when
passing to completed unramified Laurent series in the local comparison
of Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.2.
