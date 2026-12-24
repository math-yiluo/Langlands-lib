# From elliptic Galois data to ordinary global data

For a global setting `S`, the local comparison holds for the
general `GaloisEllipticDatum` of [GaloisTriple](../Elliptic/GaloisTriple.md),
whose subgroup need not have a section over the Galois group. The global
[comparison](EllipticComparison.md) sends a split `EllipticDatum` for `S.galoisL`
to a `S.Datum`. Its `EndoscopicDatum` carries a section. Applying
`S.fromGaloisElliptic_local` to `A.toGalois` gives the local condition for this
split source. The two matrix descriptions come from Kottwitz,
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
Choose one lift $(u,g)$ of $g$ in the endoscopic subgroup, which exists
because the subgroup projects onto the Galois group (`ExtensionDatum.onto`).
For $x$ above $d'(\sigma)$, put $y=uxu^{-1}$. The cocycle law applied
to $g d'(\sigma)=d(\sigma)g$ gives

$$
c(g) u c(d'(\sigma))u^{-1}=c(d(\sigma))y c(g)y^{-1}.
$$

Consequently $z'=u^{-1}z c(g)u$ is central and
$z' c(d'(\sigma)) x = x z'$. This is `IsLocallyTrivialAt.conjugate`.
`GaloisEllipticDatum.atClosureMap` uses it to transport the witnesses at the
finite and real places. At a complex place the completion is algebraically
closed, so the local absolute Galois group is trivial and $c(1)=1$ suffices
(`GaloisEllipticDatum.atComplex`). Together they give `fromGaloisElliptic_local`
for every `GaloisEllipticDatum` and every place.

The [split global construction](EllipticComparison.md) uses the inverse local correction as a witness for `Cohomologous`. Its passage to the Weil group and its comparison of outer automorphisms use the split datum.
