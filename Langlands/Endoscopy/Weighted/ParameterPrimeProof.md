# Proof of the prime and scale comparison

`parameterPrime` proves `ParameterPrimeStatement`. Its first conjunct is
`parameterModulus_pos`. For the second, a residue characteristic $p$ not
dividing `parameterModulus ψ` divides none of $2$, the two lattice indices
and the two Weyl group orders. The two index conditions give `GoodPrime`
at the residue characteristic of $F$, and the factors give the unit tests
listed in the statement. The root comparison uses `denominator` and
`rootScaling`.

`clears_rationalization` clears a single vector by induction on tensors.
For $q\otimes m$ use the denominator of $q$, and for a sum multiply the
two denominators. In `full_index_pos` the quotient of one lattice by its
intersection with the other is finitely generated. Transporting a vector
back through the linear equivalence and clearing it proves that its class
is torsion. The quotient is therefore finite. Apply this twice, once with
the character pullback and once with the identity. Finiteness of both Weyl
groups now gives `parameterModulus_pos`.

`FieldFrame.residue_char` transports the residue characteristic through
the chosen coordinates. An integer prime to this characteristic has
nonzero reduction. It is integral and outside the maximal ideal, so the
two order inequalities give `FieldFrame.ord_natCast`. This also proves
that its image is a unit in the field. Apply this to the factors of the
modulus, and map the units to the extensions. Over the residue field
one can test nonvanishing directly by `ringChar.spec`.

For a signed root match use `denominator` to clear both character
maps with the same $n$ prime to $p$. By `rootScaling`, the denominator
and the absolute numerator of the positive scale each divide $2n$.
The product of the multiplier with its denominator equals its numerator,
so additivity of order under multiplication gives order zero.
Finally `toralTransport_root` clears the matching equation on characters,
applies `toralTransport_eval` at that integral multiple, and divides by
the nonzero denominator in the field of values.
