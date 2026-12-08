# Finiteness of Harris summands at a common level and infinitesimal character

`finite_harrisSummands_of_fixedLevel_of_infinitesimalCharacter` concerns an
orthogonal family of irreducible summands in the canonical automorphic
\(L^2\) space of a division datum with compact quotient. Suppose each summand
has a nonzero vector fixed by a common open subgroup at the finite adeles.
Suppose also that it contains an isometrically embedded norm-one real factor
and that these real representations have common central and infinitesimal
characters. Under the Harris rank alternative \(3 \le n\) or a second real
place, the indexing type is finite.

Harish-Chandra finiteness, in `harrisGKFiniteness`, covers the compact-finite
modules of the real factors by finitely many models. For each occupied fiber
of this cover, choose a representative factor and compose the two
isomorphisms to the common model to obtain an infinitesimal equivalence.
`exists_normOneIsometry_of_infinitesimallyEquivalent` realizes this
equivalence by a unitary isomorphism on the norm-one group. Composing with
the isometric embedding of each factor puts a single normalized infinite
representation into every summand of that fiber. The fixed-level theorem
`finite_fixedLevel_of_mem` then bounds the fiber. Taking the finite union
gives finiteness of the indexing type.

This is the fixed-level finiteness step used for Hecke isolation in Kottwitz,
*On the λ-adic representations associated to some simple Shimura varieties*,
Invent. Math. 108 (1992), proof of Lemma 4.2, p. 661. The two successive
finiteness arguments use the compact-quotient fixed-level theorem and
Harish-Chandra's finiteness theorem as formalized for the Harris pair.
