# Pairings of field units modulo powers

For a field `F` and a natural number `n`,
`Langlands.GaloisCohomology.UnitsModPow F n` is the quotient
\(F^\times/F^{\times n}\) of the unit group by the subgroup
`Langlands.GaloisCohomology.unitsPow F n` of `n`-th powers; the Kummer sequence
in `Langlands.GaloisCohomology.Field.KummerSequence` uses the same quotient. A
bimultiplicative pairing \(F^\times \times F^\times \to \mu_n(F)\) is written in
Lean as `s : Fˣ →* Fˣ →* rootsOfUnity n F`, a homomorphism into homomorphisms
with Mathlib's group `rootsOfUnity n F` of `n`-th roots of unity as target.

## Declarations

- `Langlands.KTheory.pairingOnUnitPowerQuotient n s :
  UnitsModPow F n →* UnitsModPow F n →* rootsOfUnity n F` is the induced
  bimultiplicative pairing on power classes.
- `Langlands.KTheory.pairingOnUnitPowerQuotient_mk` (a `simp` lemma): for units
  `a b : Fˣ`, the induced pairing on the classes of `a` and `b` is `s a b`.
- `Langlands.KTheory.eq_pairingOnUnitPowerQuotient`: a pairing
  `t : UnitsModPow F n →* UnitsModPow F n →* rootsOfUnity n F` with
  `t a b = s a b` on the classes of all units `a` and `b` equals
  `pairingOnUnitPowerQuotient n s`. So the induced pairing is the only one on
  power classes compatible with `s`.

There are no hypotheses on `F` beyond being a field, and none on `n`. For
`n = 0` the quotient is `Fˣ` modulo the trivial subgroup and the target is all
of `Fˣ`.

## Construction and proofs

A private auxiliary definition descends a homomorphism
`Fˣ →* G →* rootsOfUnity n F` along the quotient map in its first argument,
using `QuotientGroup.lift`. The kernel condition takes only two facts. The
image of an `n`-th power `a ^ n` is the pointwise `n`-th power of the
homomorphism attached to `a`, because the map is a monoid homomorphism. Every
value `s a b` lies in `rootsOfUnity n F` and so has `n`-th power one. The
induced pairing applies this descent to `s`, which gives
`UnitsModPow F n →* Fˣ →* rootsOfUnity n F`. It then applies the descent again
to the flipped homomorphism, which gives the other argument, and flips back.

The formula on representatives holds by `rfl`: both quotient lifts compute
on classes by definition. The uniqueness theorem applies
`QuotientGroup.monoidHom_ext` once for each argument and then uses that
formula.

## Source

Milnor, *Introduction to Algebraic K-Theory* (1971), Remark 15.10, printed
p. 152 (PDF p. 154), source `milnor-1971-introduction-algebraic-k-theory`,
SHA-256 `cf793856c54a428593940eef304c4cec35478966b8b8525ccfc153473f3d157a`.
There, for a local field `F`, the bimultiplicative `n`-th power norm residue
pairing \(F^\times \times F^\times \to \mu_n\) is the adjoint of a homomorphism
\(F^\times \to \mathrm{Hom}(F^\times, \mu_n)\). The remark does not state the
factorization through \(F^\times/F^{\times n}\) separately. It follows from
the fact used above, which is general: every value in \(\mu_n\) has `n`-th
power one, so a bimultiplicative pairing into \(\mu_n\) is trivial whenever one
argument is an `n`-th power. This file proves the factorization for an
arbitrary field and an arbitrary such pairing. The pairings
`Langlands.KTheory.realHilbertSymbol` and `Langlands.KTheory.complexHilbertSymbol`
in `Langlands.KTheory.ArchimedeanHilbertSymbol` have the form
`Fˣ →* Fˣ →* rootsOfUnity n F` that this construction takes as input.
