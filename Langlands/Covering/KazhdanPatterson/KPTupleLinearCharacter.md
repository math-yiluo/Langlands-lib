# The tuple principal series character in a second field model

`kpTupleLinearSeries` pulls `principalSeriesOfTuple` to another field via
the inverse of a field identification applied entrywise. This is the general
field version of the pullback used at finite completions.

For a homeomorphic identification, `kpTupleLinearSeries_admissible` follows
by transport of admissibility. For a regular semisimple element and a complete
system of singleton Levi classes, `kpTupleLinearSeries_character` gives the
character value as `kpTupleLeviSum` at exponent one with the transported
characters. Indeed `kpNormalizedProductInducedFieldEquiv` realizes the pullback
as normalized induction of the pulled back character lines. These are
admissible and irreducible. `InducedLift.linear_value` applies the induced
character formula, and the rank-one determinant and trace give the values of
`kpTransportCharacter` on the diagonal entries.

Finally `kpTransportCharacter_eq_of_pow_eq` shows that equal positive integral
powers give equal character values. Applying the integer order to the equality
of powers in the original field and cancelling the exponent proves this.
