# The scalar grade in a two-block self-Jacquet filtration

`kpBlockScalarPowerValue` is the action of the power of a scalar lift on an
irreducible block factor, written as the value at the section lift times a
coefficient of modulus one.

`isIrreducible_of_scalar_subquotient_kpLeviJacquet_kpLeviInduction` concerns the
normalized Jacquet module of the normalized induction of an irreducible
metaplectic tensor back to its own two-block Levi. It assumes separated weak
support for the irreducible factors and comparison maps of cochain one for
positive-rank block shapes. A nonzero subquotient on which the block power acts
by the inducing scalar is irreducible.

The covered geometric lemma identifies the identity grade with the inducing
tensor. A competing irreducible constituent is genuine and admissible, so it
has a metaplectic tensor presentation using the same comparison map. Its weak
cuspidal flow strictly increases the scalar modulus in the chosen block.
The finite-length scalar grade comparison then bounds the length of the
subquotient by one.

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean local
field*, give the block cocycles, determinant-power restriction and weak
equivalence in §4 (Lemma 4.1, pp. 1062–1063, Definition 4.2, p. 1063, and
Remark 4.4, p. 1064). They give weak cuspidal support in §5.4, pp. 1070–1071,
and the geometric filtration in Proposition 5.7, p. 1071. The scalar exclusion
is derived from these inputs via the weak cuspidal flow and the rank count in
`KPTwoBlockScalarSeparation`. This is a Jacquet multiplicity comparison for
the common-endpoint argument underlying the unlinked-product step of their
proof of Theorem 7.5, p. 1084.
