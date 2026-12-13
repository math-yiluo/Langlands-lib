# Power classes at infinity

`archimedeanPowerIndex n w` is two for an even exponent at a real place
and one otherwise. For positive `n`, `card_unitsModPow_infinitePlace`
identifies this number with the cardinality of the Library quotient
`UnitsModPow w.Completion n`. This follows by unfolding the subgroup of
powers in NYLL's `card_infinitePlace_nthPowerQuotient`. Both possible
cardinalities are nonzero, so the quotient is finite.

If the number field contains a primitive root of order `n`, the product of
the indices over the infinite places times `n` to the degree of the field
is `n` to twice the number of infinite places. The real-valued formula
`prod_archimedeanPowerIndex_mul_degree` follows by casting the natural
number identity `prod_infinitePlace_nthPowerIndex_mul_natDegree` from
`SupportedIdeleIndex` through the product and powers. This is the form
used in the product of local masses.
