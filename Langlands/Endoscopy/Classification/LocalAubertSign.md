# Jordan data on the exchanged packet

This module expresses the finite reductions in AGIKMS, Proposition 5.1.2 and §§5.2–5.3, on the table used in the co-tempered construction. The definitions use `Packet.SignData` and `Packet.IsCuspidalChain`. They apply to ordinary and conjugate duality.

`AubertRow.Bases` gives one fixed irreducible class per good block. When the string length is odd, the class must occur at the middle position. In `OrdinaryBlocks.bases`, the self-dual first tensor factor gives this class at every length. At odd length $d$ the middle exponent $d-1-2\lfloor d/2\rfloor$ vanishes, so the twist there is trivial. `AubertRow.quadraticBases` uses the corresponding fact for the conjugate-dual strings.

An `AubertFamily.Entry` specifies a key in the degree range, a co-temperedness witness and an occurrence in its exchanged tempered packet. The key fixes the presentation of the component group and the list of good blocks. `Entry.data` records

* the number of diagonal constituents on one side of the paired part, with multiplicity,
* a multiset of triples consisting of a base, the Arthur dimension and the value on the corresponding component generator, and
* the representation sign evaluated at the original label.

The values come from the original pairing transported through `PacketTable.Swap`. The Aubert correction plays no role in these triples.

`Entry.Terminal` requires an empty paired part, sign one and a cuspidal chain for each base. `AubertFamily.Reductions` requires a step at every other occurrence. The step must lead to an occurrence of the same family. Its possible changes are removal of a paired part, removal of two entries of like parity with common base and value, removal of one even entry of value one, and shortening by two. `Packet.SignData.Step` includes the corresponding change of the representation sign in each case. This formulation records the numerical consequences needed from the representation theory. It supplies no existence theorem for the smaller occurrence.
