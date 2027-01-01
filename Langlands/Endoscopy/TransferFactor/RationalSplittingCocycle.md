# Transport of the splitting cocycle

The three lemmas in `RationalChange` compare the splitting invariants of two
rational splittings related by
[`IsSplittingConjugation`](RationalSplittingChange.md). They give the geometric
part of Langlands and Shelstad, *On the definition of transfer factors* (1987),
(2.3.1) and Lemma 3.2.A, pp. 12 and 22 of the retained text. The last step uses
the quotient torus of §3.4, p. 26. The same calculation applies at finite and
infinite places.

## Conjugation

`RationalChange.change` chooses a single conjugator $g$ carrying the new pinned
torus to the old one. Write $d_\sigma=g\sigma(g)^{-1}$, which is central by
hypothesis. Suppose $h$ and the torus isomorphism $b$ identify the old pinned
torus with the torus $T$ of a [splitting cocycle](SplittingInvariant.md) $z$.
For the new pinning, use $hg$ and $b\circ e$, where $e$ is the isomorphism
induced by $g$. Reindex `splittingTorusPart` by the supplied root bijection.
The transported characters agree, so the positivity tests on a root and its
inverse Galois translate agree. The transported coroots agree too, giving the
same product with the original $a$-data.

Write $h^{-1}\sigma(h)=nt$ in the old pinned coordinates. The hypothesis on
Tits representatives gives the new representative $g^{-1}ng$. In the cover,
$$
 (hg)^{-1}\sigma(hg)=(g^{-1}ng)(g^{-1}tg)d_\sigma^{-1}.
$$
To exhibit the new torus coordinate, transport $t$ along $e^{-1}$ and divide
by the pullback along $b\circ e$ of a representative $y(\sigma)$ of
$d_\sigma$ in $T$. Centrality makes this pullback represent the same point
of the cover. Substitution in `IsSplittingCocycle` gives the new cocycle
$zy$ for every cocycle $y$ lifting the defect.

## Lifting the defect and passing to the quotient

`RationalChange.defect` constructs such a locally constant $y$ for each
maximal preimage torus of the simply connected cover. The central point
$d_\sigma$ commutes with all its geometric points. Over the separable closure,
`baseChange_hom_ext_of_basePoints` for the smooth torus upgrades this to
equality of morphisms. The maximal torus centralizer theorem then puts
$d_\sigma$ in the image of the torus. Injectivity of the inclusion gives the
cocycle law and lets local constancy descend from the orbit map
$\sigma\mapsto\sigma(g)$.

Let $l:T\to U$ and $m:T'\to U$ be the two maps in `IsInvariantQuotient`.
For lifts $y,y'$ of the same defect, the pair
$(y(\sigma)^{-1},y'(\sigma))$ lies in the antidiagonal kernel. Thus the
pushed cocycles agree pointwise. `RationalChange.images_eq` uses the trivial
conjugating element to deduce $l_*[y]=m_*[y']$ in $H^1(F,U)$.
