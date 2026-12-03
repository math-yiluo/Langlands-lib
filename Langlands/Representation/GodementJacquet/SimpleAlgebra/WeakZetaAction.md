# Weak integration of smooth representation coefficients

The module `Langlands.Representation.GodementJacquet.SimpleAlgebra.WeakZetaAction`
constructs an endomorphism of an admissible representation from the integrals
of its individual smooth coefficient pairings. The existence theorem assumes
that group multiplication is measurable, compact open subgroups are cofinal
among the open subgroups, and the scalar weight is left invariant under some
open subgroup. Each individual weighted coefficient is assumed integrable for
the left invariant measure.

For each vector, the integral is linear in the smooth functional, by absolute
convergence. Left invariance of the weight and measure make that linear form
smooth in the algebraic dual of the contragredient representation. Admissible
smooth biduality then represents it by a vector. Linearity in the input vector
gives the endomorphism, and smooth dual separation determines it uniquely.
The predicate `HasWeakAction` also permits an inverse group argument in the
paired action. For two such endomorphisms the pairing of their composition is
the integral against `μ.prod μ` when `μ` is s-finite (`SFinite μ`) and the
product kernel is integrable. The proof applies the second pairing formula
to a translated functional and then uses Fubini.

## Origin

Godement and Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in
Mathematics 260, Springer, 1972, §4, formulas (4.2) and (4.3), printed pp. 48–49,
and §5, Proposition 5.6, printed pp. 66–67, integrate weighted representation
values and their pairings. The construction here uses algebraic smooth
biduality to recover the operator from those coefficient integrals.
