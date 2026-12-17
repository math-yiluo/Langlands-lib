# The twisted root subgroup

The statement `CameralTwistedRootStatement` is the relative form of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, Definition 2.4.5 and
Lemma 2.4.6 (pp. 35–36), using the auxiliary covers of Lemma 2.4.4. It
assumes a reduced root datum with finite root set and finite free lattices,
a base of the datum, good characteristic, and a toral twist over an arbitrary
scheme over the field. It asks that every model of the twisted fixed group
admit a subgroup `TwistedRoot`, open in the fixed group and affine over the
twisted quotient. This module states the existence assertion.

The subgroup is specified by the evaluation of the ambient group composed
with the inclusion. The resulting homomorphism on sections must be injective
and have image exactly `rootFamilies` in every compatible auxiliary torsor.
At a geometric point fixed by a reflection, equivariance makes the root
value equal its inverse. Hence it has square one. In the presence of roots
the characteristic bound excludes two, so requiring value one excludes
precisely the value $-1$ of Definition 2.4.5. Local frames reduce these
conditions to split ones, which motivates using them over arbitrary bases.

The file proves that `precomp` induces composition on sections by
associativity. For a root realization, the range equality gives existence
of a preimage and injectivity gives uniqueness. `TwistedRoot.lift_iff`
translates this into a lifting criterion for fixed sections using the
injectivity of the ambient evaluation. Smoothness follows by composition
with the open immersion. `identifiesNeutral` applies the identity component
comparison for open subgroups to obtain a commuting isomorphism for any
two models of the relative identity components.
