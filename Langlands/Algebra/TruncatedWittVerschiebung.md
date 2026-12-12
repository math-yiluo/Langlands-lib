# Verschiebung and coefficient maps on truncated Witt vectors

`TruncatedWitt.verschiebung` inserts a zero at the first
coordinate of a truncated Witt vector and shifts the other
coordinates one place. It is an injective additive map,
natural under the coefficient maps `TruncatedWitt.map`.
`verschiebungEnd` inserts a zero and discards the last
coordinate to preserve the length.

The maps descend from the ordinary Witt vector maps by
truncation. Surjectivity of truncation reduces the addition,
coefficient naturality and projection formula to the Witt
vector identities. In characteristic \(p\),
`TruncatedWitt.frobenius` acts by the coefficient Frobenius.
Both compositions of this Frobenius and `verschiebungEnd`
are multiplication by \(p\).

Insertion of a zero is the transition map in the finite
length presentation of eventually zero Witt covectors.
The Frobenius projection formula accounts for the change
of Witt scalars along this transition. See Fontaine,
*Groupes p-divisibles sur les corps locaux*, Chapter II,
§§1.4–1.6 and 2, pp. 73–85.
[Fontaine](https://numdam.org/item/AST_1977__47-48__1_0/)
