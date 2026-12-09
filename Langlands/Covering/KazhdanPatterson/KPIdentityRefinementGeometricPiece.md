# The identity piece for a common block refinement

The geometric lemma computes a Jacquet module of a normalized induction by a
filtration indexed by minimal double-coset representatives. This module
specializes the covered geometric lemma to the identity representative. The
source and target Levis meet in the Levi whose simple roots belong to both
coarse root sets.

`kpIdentityRefinementGeometricPiece` takes the relative normalized Jacquet
module on the source refinement, transports it along equality of the flattened
shapes, and applies relative normalized induction to the target Levi.
`kpIdentityRefinementGeometricPiece_isSubquotient` uses
`exists_kpRefinementGeometricPiece_isSubquotient` to realize this representation
as a subquotient of the target Jacquet module. A lift of the identity lies in
the common covered Levi. Conjugation by this lift therefore gives an isomorphic
representation on that Levi.

`leviRootSubsetEquiv_ofTriple_eq_inter` identifies the roots of the common
refinement `(a, b, c)` of `(a, b + c)` and `(a + b, c)`. The two refinement
inclusions put its roots in the intersection. Each coarse Levi has one cut,
and the fine Levi has two cuts. The cuts of the coarse Levis are distinct
because their first block sizes differ. The cardinality formula for the
union and intersection implies equality.

The identity-piece statement is derived from the covered geometric lemma as
used in Kaplan, Lapid, and Zou, *Classification of irreducible representations
of metaplectic covers of the general linear group over a non-archimedean local
field*, Proposition 5.7, p. 1071.
