# Two copies of a named tempered block

The packet in the proof of AGIKMS (arXiv:2410.13504v3), Lemma 7.2.2(3),
printed pp. 123–124, adds two copies of the length-one block. The resulting
sign comparison is used in §7.3. `InitialPairRowsStatement` is a derived
preparation for the induction calculation, allowing a general label `(b,d)`.
It translates between a catalog multiset and the parameter written in labels.

Assume the five parameter realization inputs of `InitialPairKeysStatement`,
a tensor catalog, packet coordinates, ordinary determinants, standard range,
presentation of every parameter and bijective pairings at all tempered keys
of degree at most `N`. Use a label system with `InitialPairNames.Names` and
fix a position with label `(b,d)` at any tempered key. Its block is `c`.
Set `n` equal to the rank of `b` times `d`. For the chosen representation `S`
of GL of degree `n`, `Charts` requires a listed Levi and the induction model
comparison `StarPairColumn.Models` on each one-factor presentation of `c`
between occurrences related by `InitialPairKeys.Pair`.

* From a good tempered occurrence where `c` has good type and adding `2n`
  stays within the cap, obtain an occurrence at the enlarged key within the cap.
* From any good tempered occurrence within the cap with at least two copies
  of `(b,d)`, obtain an occurrence at the reduced key.

Both conclusions give `Row` in the direction from smaller to larger. It
includes `Pair` and gives the one-factor presentation with its retained
labels, the inserted double label and the comparison of models in
`StarHeadPacket.Presents`. The exception is a split degree-zero source
and `n = 1`. There it identifies the split plane and its entire labeled
parameter. The statement makes no assertion about the multiplicity of a
particular constituent of the induction.
