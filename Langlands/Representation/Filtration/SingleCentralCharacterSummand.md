# A direct summand for one isolated scalar central character

Suppose the grades of a finite filtration carry scalar central characters, and the character of one grade differs from each of the others. Over an infinite field, the differences of character evaluations are finitely many nonzero linear forms on the central group algebra. A finite linear combination of central elements can therefore distinguish the selected character from all the others.

`singleCentralCharacterSummand` applies the one-grade eigenspace and polynomial projection to that combination. The graded projection identifies its eigenspace with the selected grade and forces every central element to act there by the selected character. The polynomial projection fixes this space, and any linear operator commuting with the center commutes with the central combination and hence with the projection. This is the linear algebra used to split off a uniquely characterized Jacquet summand in Waldspurger 1991, III.5.
