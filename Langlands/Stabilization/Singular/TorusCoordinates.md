# Matching cocharacters by geometric conjugation of maximal tori

Let $K$ be a separable closure of a field $F$. Let $M$ be `DiagramPinned` over $F$ with pinning over $K$ and connected reductive underlying group $G$. Suppose its pinning torus $P$ is maximal in $G$ over $F$ and its chamber is rational, so the ordinary Galois action on its root datum equals the star action. Let $i:T\to G$ be another maximal torus over $F$.

`TorusCoordinatesStatement` gives a point $g\in G(K)$ and an isomorphism $c:T_K\simeq P_K$ induced by conjugation by $g$. For every such conjugation, postcomposition by $c^{-1}$ on cocharacters defines `LieGeometricCoordinates` for $M,T$. In particular, writing this identification as $e$, for every $\sigma\in\mathrm{Gal}(K/F)$ there is a Weyl element $w$ of the pinned datum such that

$$e((w\,\mathrm{star}(\sigma))^\vee y)=\sigma^{-1}e(y)$$

for all cocharacters $y$ of $P_K$, with the contravariant coweight convention of the root pairing. These coordinates concern the two tori alone and require no regular Lie element.

This identification supplies the Weyl correction for the matching-torus argument in Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §7, Proposition 7.5, especially the comparison of actions in (7.5.1). It is derived by comparing the conjugator with a Galois translate.
