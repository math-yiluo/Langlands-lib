# Witt covectors with a nilpotent tail

`WittCovector.Full` consists of sequences whose entries
sufficiently far left belong to a nilpotent ideal.
`TailBound` packages the ideal, the starting index,
and an exponent that kills its power. Merging two
bounds uses the sum of the ideals and the later start.

The addition, negation, and scalar multiplication
of covectors take the stable coefficients of the
finite-window operations. The constructions preserve
a common nilpotent tail bound. To check a tail entry,
reduce the corresponding prefix of the Witt window
modulo the tail ideal. The input prefixes vanish, so
the output prefix vanishes as well.

The sequence and operation definitions follow Fontaine,
*Groupes p-divisibles sur les corps locaux*, Chapter II,
§§1.4–1.6 and 2, pp. 73–85.
[Fontaine](https://numdam.org/item/AST_1977__47-48__1_0/)
