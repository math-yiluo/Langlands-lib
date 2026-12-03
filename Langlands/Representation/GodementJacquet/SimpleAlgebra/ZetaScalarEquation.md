# Scalar comparison of the two cuspidal zeta actions

The module `Langlands.Representation.GodementJacquet.SimpleAlgebra.ZetaScalarEquation`
proves `exists_zetaAction_scalar` for an irreducible admissible representation
of the units of a central simple p-adic algebra of degree `n`. The algebra
has its module topology, and both the algebra and the units have their Borel
σ-algebras. If the two Mellin actions satisfy `HasZetaActionPair`, the second
family is one scalar multiple of the ordinary family.

For a compact open subgroup `K` of the unit group, the function
`normalizedSubgroupTest` extends the characteristic function of `K` to the
algebra and divides it by the measure of `K`. The open embedding of the units
and compactness of `K` give an additive Schwartz–Bruhat test. For a unit
Haar measure and a subgroup in the reduced norm order zero kernel, integration
against this test gives the ordinary projection onto `K`-fixed vectors at
every exponent.

Write `e_K` for this test and `P` and `Q` for the two actions. The exchange
with both tests equal to `e_K` shows that `Q(e_K)` preserves the `K`-fixed
vectors. For any vector `v`, choose such a subgroup fixing `v` and define
`L(v) = Q(e_K)v`. The exchange for nested subgroups gives independence of
that choice by passing through their intersection. The same intersections
prove linearity. The exchange with arbitrary tests then yields
`L P(Φ) = Q(Φ) = P(Φ) L`. For the left pullback `Φ_g(x) = e_K(g⁻¹x)`,
the translation formula is
`P(Φ_g) = simpleWeight T n g s • (ρ(g) ∘ P(e_K))`.
The projection acts first and fixes both `v` and `L(v)`. The representation
then acts by `ρ(g)`. Cancelling the nonzero weight shows that `L` intertwines
the representation. Admissible Schur's lemma makes `L` a scalar.

Godement and Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in
Mathematics 260, Springer, 1972, Proposition 4.5, printed pp. 52–53, and
Proposition 5.8, printed pp. 68–69, obtain the scalar from the exchange of
zeta operators. Proposition 5.5(1), printed p. 62 (PDF p. 72), supplies the
fixed-vector tests used in Proposition 5.8. The compact open tests implement
that step in the Lean argument.
