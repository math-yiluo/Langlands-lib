# Testing monodromy by pullback of sections

The representation on an open of the support in the proof of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Proposition 7.7.4, can
be tested on field automorphisms. The following auxiliary calculations
explain which actions to compare.

For a point $t:\operatorname{Spec}\Omega\to U$ with $\Omega$
algebraically closed and a self-map $a$ over $U$, `fieldPull` acts
on the value of a condensed module at $t$. It writes a vector as a
section, pulls that section back by $a$, and evaluates the resulting
section using [fieldSectionValue](FieldSections.md). The composite
pullback is identified with pullback along $t$ by $at=t$, where the
composition is in diagrammatic order. `fieldPull_naturality` follows
by naturality of the pullback composition isomorphism. `fieldPullAt`
conjugates this function by a specified comparison of fibre functors.
For an adic sheaf, `adicFieldEquiv_pull` identifies the action on adic
global sections with `fieldPull` on its condensed model. It suffices
to use [the formula on maps from the unit](GenericStalk.md), since
every stalk vector is so represented.

For a lisse sheaf and $t$ defined over a field $K$ with geometric lift
over $\overline K$, `monodromy_globalSections` identifies the action
of the path of $\sigma\in\operatorname{Aut}_K(\overline K)$ with
pullback by $\operatorname{Spec}\sigma$ on adic global sections. Indeed,
[transport on the lisse stalk](../../Correspondence/Laumon/FieldMonodromyBaseChange.md)
is restriction over $U$, and the composition and congruence isomorphisms
for adic pullback induce the corresponding underlying sheaf maps.

`CoversMonodromy.of_genericGalois` treats a regular irreducible locally
Noetherian open $U$ at a generic point $b$. If a group representation
realizes, under a fixed stalk comparison, the operator for every
$\kappa(b)$-automorphism of its algebraic closure, it realizes every
loop operator. This is [generic Galois surjectivity](GenericGalois.md)
applied to the hypothesis of the [lifting criterion](GenericIntertwiners.md).
Different automorphisms may use different group elements.
