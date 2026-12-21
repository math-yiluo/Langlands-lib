# Weil blocks of a co-tempered parameter

The generator calculation in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
Corollary 4.4.5 and §5.2, compares lengths over the same irreducible Weil
representation. The field coordinates of `StarFieldModels` allow the same
calculation for ordinary and conjugate duality. This module gives a deduction
for a parameter with a specified tempered source, using the interchange of
the two special linear factors as in §6.3.

`StarFieldModels.trivialDeligne` assumes presentations at all keys,
`PacketCoordinates`, closure of the block classes under interchange, and
the three comparison statements `FieldExchangeStatement`,
`StarCatalogStatement` and `SwapLabelsStatement`. These give a permutation
of the field classes and identify the permuted multiset at the given key
with the multiset at the original tempered key. Each block in the latter
has Arthur length one. The tensor formula then makes the Arthur action
trivial, since the only monomial has degree zero. This property passes
through conjugacy and interchange. Taking the entries indexed by the first
Arthur monomial on both sides gives trivial Deligne action on the first
factor for every block, including those in the paired part.

`first_eq` shows that evaluation of that first factor at any Deligne
argument agrees with restriction to the norm graph. Every operator is
therefore still attained on that graph. The irreducibility criterion for
pullback gives the simple Weil representation in `weilBlock`.

For a good block of length $a$, `weil_parity` applies the extremal column
pairing to the tensor formula and restricts along $w \mapsto (w,1)$. This
homomorphism preserves the conjugation and its square datum. By `first_eq`
the resulting representation is the one on the norm graph. Its sign is
$\epsilon(-1)^{a-1}$, with $\epsilon$ the common sign of the good blocks.
For equal Weil bases, `even_iff` transports one pairing through a Weil
equivalence and applies parity uniqueness. Cancelling the common sign gives
equality of length parity. No irreducibility of the entire parameter is
required.
