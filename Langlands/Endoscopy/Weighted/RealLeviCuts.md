# Real directions and joins of invariant Levi cuts

The real flats in the Levi splittings of C. Halleck-Dubé, *The weighted
fundamental lemma for non-split groups*, arXiv:2611.26750v1, §§16–17,
are defined by root equations. This module proves that using arbitrary
fixed real directions to impose those equations gives the same root sets
as `InvariantCut`. It also supplies the join identity for successive descent
in `LeviRegrouping`.

`of_separates` proves that a set of roots is an invariant cut if each
omitted root can be excluded by a cut containing the set. Only finitely
many roots need to be excluded, and `InvariantCut.inter` realizes a binary
intersection by a single direction.

For `of_linear`, the image of the character lattice in a torsion-free
abelian group is finitely generated and torsion-free, hence free over the
integers. Each nonzero value of a root is detected by an integral linear
functional on that image. Composing these functionals with the invariant
map gives the separating cuts. `of_fixed` applies this to evaluation by a
fixed real cocharacter. The converse is `InvariantCut.exists_vector`.

`closure σ S` is the intersection of all invariant cuts containing $S$.
Every vector of the fixed flat of $S$ vanishes on this closure, since its
zero roots form one of the intersected cuts. The converse follows by
inclusion. The join in `InvariantCut.Interval` therefore takes the closure
of the union. `flat_sup` shows that its flat is the intersection of the two
original flats.
