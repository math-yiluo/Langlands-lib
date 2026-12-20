# Descent of the unit group of a finite locally free cover

`UnitRestriction.of_affine` reduces `UnitRestrictionStatement` to
representing the following functor on every affine base $Y$ for $p:X\to Y$
finite, flat and locally of finite presentation.

$$
T \longmapsto \operatorname{Hom}_X(T\times_Y X,\mathbb G_{m,X}).
$$

The local hypothesis supplies a smooth affine $Y$-scheme and equivalences of
sets natural in **all** $Y$-schemes $T$. There is no need to choose local
group structures or specify transition maps.

For any $p$, `restrictionSheaf p` is the fppf sheaf obtained by applying
`weilRestriction p` to the sheaf represented by $\mathbb G_{m,X}$. Its values
are the displayed sets with a universe lift. For a cartesian square with
bottom arrow $b:Y'\to Y$ and top arrow $q:X'\to X$, `restrictionSheafIso`
identifies restriction to $Y'$ with the sheaf for $X'\to Y'$. First
`weilRestrictionBaseChangePresheafIso` compares the two pulled back tests.
Then `schemeYonedaBaseChangeIso` and `Gm.baseChangeIso` identify the
restriction of the multiplicative group along $q$ with $\mathbb G_{m,X'}$.

The three hypotheses on $p$ persist on the affine open cover of $Y$.
The comparison just proved converts the affine models into representatives
of restrictions of one sheaf. `LocalRepresentation.exists_representation`
glues them. Affineness and smoothness of the resulting structure map follow
from `LocalRepresentation.property_of_local_representations` applied to the
same cover and the same representatives.

Finally `groupOfModel` composes the representing equivalence with
`Gm.homEquiv` to obtain the global units of each pulled back test.
`Gm.homEquiv_comp` identifies the restriction maps with pullback of units.
The resulting functor takes values in commutative groups.
`CommGrpObj.ofRepresentableBy` gives the group structure on the representing
scheme, and `yonedaGrpObjIsoOfRepresentableBy` promotes the equivalences to
natural group isomorphisms. This construction derives the descent step from
the Library's sheaf and base change results and Mathlib's representation of
group-valued functors.
