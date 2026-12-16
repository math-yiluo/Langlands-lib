# Power bases and generic étaleness

`Langlands.Ngo.LinearSpringer.spectralOrder` proves `SpectralOrderStatement`.
It formalizes the order and generic algebra of Ngô, *Le lemme fondamental
pour les algèbres de Lie*, §3.6, printed pp. 45–46
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).

The powers of the distinguished root give a basis of the order over the
power series ring $O$. Monicity survives passage to the Laurent series field
$F$, preserving the degree. The map $F\otimes_O B\to E$ induced by
`orderMap` sends $1\otimes Z$ to the distinguished root by `orderMap_root`.
Every polynomial in this root lifts by evaluating the same polynomial in
$1\otimes Z$. Thus the map is surjective, and equality of the dimensions
makes it bijective. Freeness gives flatness of $B$, so extending the injection
$O\to F$ by tensoring with $B$ gives the required injection of the order.

`etale_adjoinRoot` uses a Bézout relation for the polynomial and its
derivative to form a standard étale presentation with $1$ as the element to
invert. Localization at this unit leaves the quotient unchanged. The proof
uses separability only after extension of coefficients to $F$.

Finally $B$ is finite over $O$. Every element of $E$ integral over $O$ is
integral over $B$ by extending coefficients of a monic relation. The converse
follows by transitivity, identifying the ring of integers with the
normalization in $E$. The map into it is injective by composition with the
inclusion in $E$.
