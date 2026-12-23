# Extending the tempered table by the Aubert packets

AGIKMS, Theorem 5.4.1 (pp. 102–103), defines a co-tempered packet by
taking the Aubert duals of the members of a tempered packet and correcting
the pairing. The construction here addresses how this prescription can
be used together with an existing tempered assignment.

Fix a packet table `B` and an `AubertFamily` `U` through standard degree
$n$. The table `U.extend` keeps the same group models, parameters and
block data. At a non-tempered co-tempered key of degree at most $n$ it
uses the packet `AubertRow.packet` with its corrected pairing. It keeps
the original packet everywhere else.

`U.installed` uses the same source maps, component identifications,
weight strings and duality on this extended table. The source of every
row is tempered. Thus `old_eq` follows by applying the same transport of
labels and pullback of pairings to the unchanged source packet. Applying
the co-tempered construction to this equality gives `packet_eq`. The
sign condition and the virtual character comparison are equivalent
before and after the extension by the same source equality.

`assigned_iff` identifies the remaining compatibility condition exactly.
Where both prescriptions apply, `U.Overlap` requires agreement with the
original tempered packet up to a bijection preserving labels and pairings.
On the other co-tempered entries in range the identity bijection works.
Conversely, assignment on the extended table restricts to agreement on
the overlap because all tempered entries were retained.
