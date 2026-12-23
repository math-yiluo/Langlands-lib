# Restriction of charts through an intermediate Levi

The face expansion in Waldspurger, *Endoscopie et changement de
caractéristique. Intégrales orbitales pondérées* (Ann. Inst. Fourier
59, 2009), §§4.7 and 5.3, uses a parabolic \(Q\) with Levi \(L\)
containing \(M\). The following constructions address two requirements
for using this face in the chart of the ambient group \(G\).

## Compatibility of the charts

`Facet.Chart.Restricts.torus_reverse` identifies points on the pinned
geometric torus of \(L\) with points on that of \(G\), in the reverse
direction to the torus clause of `Restricts`. The labeling by the
same character lattice gives a homomorphism from the characters of
the ambient torus to units by evaluation at the given point of the
smaller torus. Extend this homomorphism to the group algebra and
specialize the universal point of `SplitCharacterPoint`. Its character
values agree by construction. Applying the forward torus clause to
this point recovers the given point since characters separate points
of a split torus.

Suppose the charts of \(L\) and \(M\) are both restrictions of that
of \(G\), the embedding of \(M\) factors through \(L\), and the
labeled roots of \(M\) are among those of \(L\).
`Facet.Chart.Restricts.of_comp` deduces that the chart of \(M\)
restricts that of \(L\). For torus points, use the reverse correspondence
and cancel the embedding of \(L\). For Lie coordinates, apply its
injective differential and use transitivity of insertion of zeros
in the missing root coordinates.

## The Iwasawa covering

`LocalParabolics.enlarge` equips a given rational parabolic \(Q\)
and Levi \(L\) with the covering for the original compact, starting
from a complete list of parabolics of \(G\) with Levi \(M\).
Containment of \(M\) in \(L\) is required on all test schemes.

`LocalParabolics.exists_chamber` first chooses cocharacters \(\chi\)
and \(\tau\) for \(Q,L\) and for one of the listed parabolics with
Levi \(M\), respectively. Since \(\tau\) takes values in \(M\), it
centralizes \(\chi\). A commuting refinement has parabolic contained
in \(Q\) and centralizer \(L\cap M=M\). `fixedLeviParabolicModel`
represents this parabolic with the original embedding of \(M\).
Completeness places its subgroup functor on the list. The corresponding
embedding factors through \(Q\), so every Iwasawa factorization for this
entry also gives one for \(Q\).
