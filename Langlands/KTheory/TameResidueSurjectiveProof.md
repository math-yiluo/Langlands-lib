# Surjectivity of the tame residue map

The theorem `Langlands.KTheory.tameResidue_surjective` proves
`Langlands.KTheory.TameResidueSurjectiveStatement v` for every field `F` in
any universe and every `v : Valuation F ℤᵐ⁰`. If `v` is surjective, then
`MilnorK2.tameResidue v` maps `MilnorK2 F` onto the unit group of the residue
field of `v.valuationSubring`.

## Proof

Assume `v` is surjective. Choose `p : F` with `v p = WithZero.exp (-1)`.
This value is nonzero, so `p` defines a unit `π : Fˣ`. Since
`valuationOrder v π` is the negative of the logarithm of `v p`, it equals
one.

Given a residue-field unit `z`, use Mathlib's
`ValuationSubring.surjective_unitGroupToResidueFieldUnits` to lift `z` to
`u : v.valuationSubring.unitGroup`. The preimage of `z` under the residue
map is the Milnor symbol `{u, π}`. The Library lemma
`MilnorK2.tameResidue_symbol_unitGroup_uniformizer` evaluates the residue
of this ordered symbol as the reduction of `u`, which equals `z`.

## Sources

John Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics
Studies 72 (1971), printed p. 98 (PDF p. 102). The sentence following
Lemma 11.5 states surjectivity for a discrete valuation, defined there
using an order onto the additive integers. Literature ID
`milnor-1971-introduction-algebraic-k-theory`, SHA-256
`cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`.

H. Bass and J. Tate, *The Milnor ring of a global field*, Algebraic
K-Theory II, Lecture Notes in Mathematics 342 (1973), Proposition 4.5(a),
printed p. 370 (typescript p. 22, PDF p. 24), gives graded surjectivity.
Proposition 4.5(e), printed p. 371 (typescript p. 23, PDF p. 25),
identifies the degree-two map with the tame symbol in the orientation
used here. Literature ID `bass-tate-1973-milnor-ring-global-field`, SHA-256
`e1ac8c15b1d5c1ef9d1512e7aec48720aa1ce97880e5b55e002d9617b361654f`.
