# The additive group structure on a commutative coset quotient

For a monomorphic inclusion into a commutative group scheme, the sheaf of
cosets for the right action inherits a commutative group structure. The construction uses
pointwise quotient groups and étale sheafification.

`pointPresheaf` takes the quotient of the group of points on each scheme test
by the range subgroup on that test. Restriction descends by naturality of the
range subgroup. The right difference of two points lies in the range subgroup
exactly when they belong to the coset relation, so `pointPresheafIso`
identifies the underlying presheaf with the presheaf of equivalence classes
of that relation. The comparison is natural by its formulas on representatives.

The identification `groupSheafIso` then follows from compatibility of the
forgetful functor with sheafification. It expresses the group structure on
the canonical quotient of the smooth coset relation when the subgroup is
smooth. This is the group structure used in Milne's *Algebraic Groups*,
§5, in the proof of Theorem 5.14 for normal subgroups.
