# Self-duality of finite group representations from lattices

`Langlands.Representation.LatticeSelfDualityStatement` asks for a perfect
invariant bilinear pairing on \(k\otimes_{\mathbb Z}X\) whenever `X` is a
finite free integral lattice with an action of a finite group `G` and the
order of `G` is nonzero in the field `k`. The pairing is expressed as a
linear equivalence to the dual. Its invariance uses the given integral
action on both arguments after scalar extension. No symmetry or canonical
choice of pairing is asserted.

## Motivation and derivation

This internal statement allows the replacement of the dual of the toral Lie
algebra by the toral Lie algebra in the invariant calculation in Ngô Bảo
Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), printed p. 49, Corollary 3.8.3. Here `G` is the Weyl group, `X`
the character lattice and the order condition follows from the characteristic
bound discussed on printed p. 8, §1.1. The source is
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
The general lattice assertion is auxiliary.

One route is to sum translates of a positive integral dot product. This
identifies the rational representation with its dual and embeds the lattice
in its integral dual with finite index. In characteristic `p` an averaged
integral form might become singular after reduction. Instead, compare the
reductions of the two commensurable lattices. A step of index prime to `p`
induces an isomorphism. For a step \(pM\subset L\subset M\), the reductions
of `L` and `M` have the same two successive factors in opposite orders,
namely \(M/L\) and \(L/pM\). Multiplication by `p` identifies the former with
\(pM/pL\). Semisimplicity away from the group order permits both sequences
to split equivariantly. This module states the result.
