# Relative cover data for a maximal torus and the whole group

`LeviGeometricEndpointsStatement` specializes the geometry of T. Kaletha,
*On L-embeddings and double covers of tori over local fields*, Amer. J.
Math. **148** (2026), Lemma 6.1.1, Definition 6.1.2, Lemma 6.1.6 and
Fact 6.1.7, pp. 1277–1280 (`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).
These are derived special cases of the inputs to the pullback in
Definition 6.4.1(1), p. 1283. The proposition concerns the signed sets,
their labels and the maps between them, before forming covers of points.

Let $G$ be a connected reductive group over $F$, and let $K/F$ be a field
extension.

## A maximal torus $i:S\to G$

The inclusion is twisted Levi. The identity of $S$ gives both its
abelianization and its largest central subtorus, and is a maximal torus
in $S$. The induced map to the abelianization is the identity.

When $K$ splits $S$, the internal root set of $S$ is empty, its Weyl group
is trivial and the complement is all of $R(S,G)$. A `LeviCoverDiagram`
exists for these choices, with the identity also giving the inclusion of
the central torus in the maximal torus. In every such diagram, each orbit
is the singleton of its representative and every nonzero central weight
has multiplicity one. There are bijections $c,o,b$ from the complement,
the orbit set and the central weight set, respectively, to $R(S,G)$.
Each intertwines the $\operatorname{Aut}_F K$ action and negation and
preserves the character labels of the cover data. They satisfy

$$
o(\pi(\alpha))=c(\alpha),\qquad b(r(O))=o(O),
$$

where $\pi$ projects to orbits and $r$ restricts to the centre. The
bijection $b$ preserves the underlying character of each weight. Thus
both reductions identify with the identity on the full root set.

## The identity of $G$

This too is a twisted Levi inclusion. At every maximal $F$-torus the
relative root complement and its orbit set are empty. The type of
compatible families `LeviOrbitLimit` is empty as well. For every largest
central subtorus of $G$ the nonzero weight set is empty, as the centre
acts trivially by conjugation. These assertions require no splitting
hypothesis on $K$.
