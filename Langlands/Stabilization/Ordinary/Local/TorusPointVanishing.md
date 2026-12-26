# Vanishing on local points of a torus

`TorusPointVanishingStatement` gives a criterion derived from Arthur,
*A stable trace formula III*, §8, Lemma 8.1, pp. 118–124. Lemma 7.2(iv),
p. 98, supplies the motivation for using three isomorphic local data.
The criterion combines `TorusPrincipalPointsStatement` with
`CharacterPlaceVanishingStatement` so that the three terms in (8.2)
can be evaluated on the completions of a single rational point.

Let $T$ over a number field $F$ be a torus split by a finite Galois
extension $E/F$ with group $G$. Write $D$ for its cocharacter lattice
over $E$. The statement provides additive identifications
$$
r:(E^\times\otimes D)^G\simeq T(F),\qquad
t_H:(M\otimes D)^G\simeq T(F_{v_H})
$$
for every full decomposition place $H$ with the given common multiplicative
module $M$. After extension to $E$ and $E_{w_H}$ respectively, these
maps agree with cocharacter evaluation, using $H.q$ locally. In this
additive notation negation on points means inversion.

Take three such places $P,Q,U$ with distinct upper places and the matching
conditions `P.Matches Q` and `P.Matches U`. Let $V$ be a finite set of
finite places of $F$ containing the three lower places. Let $W$ be any
finite set of finite places of $E$ above $V$ omitting the three upper
places. Choose finitely many nonzero integral linear forms on $D$.
Regularity means that every corresponding character has nonidentity
value. Give $T(F_{v_P})$ the topology `P.characterTopology (t P)`
induced by all character values.

Suppose $e$ is complex valued and continuous on the regular locus there,
with $e(x)+e(-x)=0$ on this locus as in (8.3). Group the remaining
terms into a complex function $k$ on the image of the character
coordinates $b$ of invariant idèle tensors at $W$ and all infinite
places of $E$. Assume $k$ is continuous on the part of this image
regular in every retained component.

For a rational point $y$, let $a$ be the principal idèle tensor of
$r^{-1}y$, and write $y_H$ for the extension of $y$ to $F_{v_H}$.
Assume the identity
$$
e(y_P)+e(t_P t_Q^{-1} y_Q)+e(t_P t_U^{-1} y_U)+k(b(a))=0
$$
whenever $r^{-1}y$ is regular over $E$ and `outsideValues D V a` is
zero. The latter condition expresses boundedness by vanishing valuations
above places outside $V$ that do not split completely in $E$. Then $e$
vanishes on the regular locus of $T(F_{v_P})$.

The criterion assumes the matching data and this form of (8.2). It does
not construct the globalization, identify the designated characters
with roots, compare the character topology with the scheme point
topology, or derive the sum identity from the trace formula.
