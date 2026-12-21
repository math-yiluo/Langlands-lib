# Rational classes of the split torus twisted by inversion

This example specializes the matching and component conventions of
Waldspurger, *À propos du lemme fondamental pondéré tordu*, §§2.1 and
2.4–5, pp. 120–122 and 123–124. Take \(M=G=\mathbf G_m\) with the
automorphism \(x\mapsto x^{-1}\), the trivial character and the origin
with coordinate one. The connected fixed dual torus is trivial, so
the endoscopic group is trivial. There is just one geometric class,
since over an algebraic closure squaring is surjective. The matching
locus used here is all of \(F^\times\). The formal calculation starts
with this locus and the bitorsor on rational points.

Right conjugation sends \(\delta\) to \(\delta/x^2\). Thus the rational
classes are indexed by `Classes F`, the quotient of \(F^\times\) by
squares. The full centralizer is the kernel of squaring, whereas the
connected centralizer is the trivial subgroup in characteristic zero.
`component` computes the relative index of the trivial subgroup in
the full centralizer using the primitive second root of unity \(-1\).

Suppose \(F\) is a nonarchimedean local field of characteristic zero
with residue characteristic greater than two. `K F` is the group of
units of the valuation ring, using the normalized integer valuation.
The proof of `card_units` identifies the residue characteristic via
equality of the valuation subrings. It then uses
`mixed_unitIndex_of_coprime` from `FieldUnitPowerIndexFormulas` to
compute the unit power index as the order of the kernel of squaring.
`fieldIndex_eq_mul_unitIndex` supplies the additional factor of two
from the value group, giving four field square classes.

`unitClass_ker` shows that a unit which is a square in the field is
already a square in the units, by taking valuations. Consequently
exactly two field classes meet the hyperspecial subgroup.
`Representatives` chooses one unit in each of these classes and an
arbitrary representative in each other class. Such choices exist and
give `MatchingRepresentatives`. For every choice `support_iff` identifies
the full preimage of the unit under the orbit map. It is \(K\) for the
two supported classes and empty for the others.
