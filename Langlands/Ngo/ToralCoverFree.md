# A basis over the Weyl invariants and faithful flatness

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS **111** (2010), §1.1, pp. 8–9, introduces the map
\(\pi:\mathfrak t\to\mathfrak c\) by inclusion of the Weyl invariants and
states its finiteness and flatness on p. 9. The published text has literature ID
`ngo-2010-fundamental-lemma-published` and SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

Both statements in `Langlands.Ngo.ToralCoverFree` use a finite reduced root
datum with base \(b\) on two finite free integral lattices. They impose
`GoodCharacteristic k b`, the bound on p. 8 extended to the empty set of roots
as in `Langlands.Ngo.GoodCharacteristic`. The field may be finite. The
character lattice is the entire lattice \(X\), retaining the central directions.

`ToralCoverFreeStatement` asks for an actual module basis of
\(S=\operatorname{Sym}_k(k\otimes_{\mathbb Z}X)\) over \(S^W\) indexed by
`Fin (Nat.card P.weylGroup)`. This is a strengthening of the flatness assertion
for the split quotient. Its motivation is to lift a basis of coinvariants and
use the degree-lowering differences \((1-s_\alpha)/d\alpha\) for reflections
to detect linear independence. The rank corresponds to the order of the group
acting on the generic fibre. For the empty root system the Weyl group is
trivial and the requested basis has one element, even when \(X\) has rank zero.

`ToralCoverFlatStatement` gives flatness and surjectivity on schemes for
`(toralCover k P).left`. These are the properties of the spectrum map of a
faithfully flat algebra, as supplied by a nonzero free module. The scheme
form takes \(k\) and \(X\) in the same universe. The basis statement allows
independent universes. The module specifies these results without their proofs.
