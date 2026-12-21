# From elliptic Galois data to ordinary global data

For a global setting `S`, `S.fromElliptic A` sends an `EllipticDatum` for
`S.galoisL` to a `S.Datum`. The two matrix descriptions come from Kottwitz,
*Stable trace formula: cuspidal tempered terms* (1984), §§7.1–7.3,
pp. 629–630, and Kottwitz–Shelstad, *Foundations of twisted endoscopy*
(1999), §2.1, (2.1.4a), p. 17. This comparison uses the ordinary case with
prescribed cocycle $1$. The actual conjugation cocycle $c$ is retained.
The comparison requires only the local triviality in Kottwitz (7.1.2).

## Changing embeddings at a place

`ClosureMap.fieldEmbedding` takes the map of rings underlying the geometric
choice of algebraic closures. `fieldEmbedding_res` identifies its decomposition
map with the restriction in the geometric data by applying faithfulness of
`Spec` to the equivariance square. By normality, any two such embeddings
differ by a global Galois automorphism $g$. Thus `res_conjugate` gives
$d'(\sigma)=g^{-1}d(\sigma)g$ for the two decomposition maps.

Suppose $z$ in the dual center satisfies
$z c(d(\sigma))y=yz$ for every matrix lift $y$ of $d(\sigma)$.
Choose a lift $(u,g)$ using a section of the endoscopic subgroup.
For $x$ above $d'(\sigma)$, put $y=uxu^{-1}$. The cocycle law applied
to $g d'(\sigma)=d(\sigma)g$ gives

$$
c(g) u c(d'(\sigma))u^{-1}=c(d(\sigma))y c(g)y^{-1}.
$$

Consequently $z'=u^{-1}z c(g)u$ is central and
$z' c(d'(\sigma)) x = x z'$. This is `IsLocallyTrivialAt.conjugate`.
It transports the witnesses at the finite and real places. At a complex
place the completion is algebraically closed, so the local absolute
Galois group is trivial and $c(1)=1$ suffices.

## Comparison of the data

The inverse of the local correction gives the witness in the convention
of `Cohomologous`. Thus `fromEllipticGalois` uses the same subgroup,
semisimple element and conjugation cocycle as `A` and verifies
`locallyCohomologous` at every place. `fromElliptic` then pulls this datum
back along the projection of the global Weil group to the Galois group.

Ellipticity is preserved. `fromElliptic_isEquivalence_iff` identifies the
equivalences of the images with the matrices witnessing `EllipticDatum.IsIso`,
including the central ambiguity of the semisimple element in (7.3.1).
On the Galois form this follows from the definitions. For the pullback it
uses density of the projection as in `Ordinary.WeilPullback`.
`fromEllipticOut` gives a group isomorphism on outer automorphisms.
Membership in the elliptic index set outside a given set of places also
requires relevance and unramifiedness. These conditions are separate from
this comparison.
