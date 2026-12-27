# Positive auxiliary occurrences

`LatePositiveStatement` supplies the `LocalGeneration` input of
[late assembly](LateAssembly.md) by a conditional argument using the
earlier tempered and co-tempered rows. It concerns the group itself,
as in Arthur, *The Endoscopic Classification of Representations*,
(7.1.8)–(7.1.9) on p. 390, Lemma 7.1.2(a) and Proposition 7.2.1(iii)(a), and
Mok, *Endoscopic classification of representations of quasi-split
unitary groups*, (8.2.8)–(8.2.9), Proposition 8.2.4(a) and (8.3.3).

For an auxiliary place `P`, `DualRow` takes a co-tempered key and
an [Aubert family](LocalAubert.md) through its degree. The supplied
assignment identifies the constructed packet with the packet at that
key, including the overlap character, up to renumbering occurrences.
At the **tempered** source of the swap, `PairingBijection` requires
that the pairing give a bijection from occurrences to characters.
`LocalSystem.PadicAt.tempered` records this separately from
`ComponentTemperedSubset`. The condition `TemperedSubset` concerns
injectivity of the occurrence labels and temperedness of the members.
The sign input consists of bases and [Jordan reductions](LocalAubertSign.md)
for the family, following Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical
groups*, Proposition 5.1.2 and §§5.2–5.3.

`DualRow.positive` selects occurrences labeled by the dual of an old
member $\pi$ satisfying
$$
\langle s_\psi,\pi\rangle=\beta(\phi)\beta(\pi).
$$
Here the left side uses `Swap.old` and the distinguished element of
the target presentation. The two factors on the right are the
infinitesimal sign on the blocks and the supplied duality sign on
the old label. This is the sign convention of `AubertRow.Star`.
The passage from this formula to identities of distributions, including
the interpretation in Mok (8.2.8), needs the separate virtual character
and normalization results.

The conclusion `Full` at each place says all occurrences are positive,
the pairing on the full quotient is bijective and its restriction to
`AuxiliaryPlace.components` is surjective. Restriction matters for
the determinant condition, particularly in even orthogonal type.
`Places.withSigns` replaces the auxiliary subsets by these sign-defined
subsets on the same places, tables and blocks. The restricted characters
then generate the local character group and include its identity.

This is a sufficient local argument using stronger packet information
than the generation assertion alone. It neither derives the row data
from tameness nor uses the final global comparison, late unitarity or
exhaustion. There is no assertion for a proper Levi.
