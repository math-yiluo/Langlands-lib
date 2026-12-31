# A pinning with prescribed geometric torus labels

`Chart.exists_labelledPinning` treats a connected reductive group $H$ over
$l$ and an isomorphism $f:M\simeq H_E$ over a Galois extension $E/l$ with
$E$ infinite. A split pinning $p$ of $M$ has torus $U$ and inclusion
$i:U\to M$. Its `LeviCoordinates` $L$ identify the character lattice with
$D.X$ and index the roots by $R$. A nonzero vector in each indicated root
space is given. The hypothesis says that the Galois action on the image of
$U(E)$ under $f i$ can be realized by acting on all the labelled character
values componentwise.

The conclusion gives a split pinning $q$ of $H$ with coordinates $J$.
For each $l$-point of its torus, the extended image in $H(E)$ is the
image of a point of $U(E)$ whose $L$-character values are the extensions
of the corresponding $J$-character values.

## Descending the inclusion

`torusModel` chooses a split torus $T$ over $l$ and an isomorphism
$e:T_E\simeq U$ by using a product of copies of the multiplicative group.
Suppose two points of $T_E$ are related on all characters by $\sigma$.
Pulling characters back along $e$ shows that the second point maps to the
witness in the Galois hypothesis for the first point. Here `matchPoint`
uses separation of points by characters of a split torus. The criterion
`Chart.descendHom` from `FacetChartTorusDescent` therefore gives a map
$m:T\to H$ with $m_E=f i e$.

The geometric map is a maximal torus inclusion by transport through the two
isomorphisms. In `reflectMaximal`, faithful flatness of the field extension
first descends the closed subgroup property. `IsMaximalTorus.of_baseChange`
then gives maximality over $l$. In `descendPinning`, root datum existence,
a choice of base for the reduced root datum and
`RootPinning.ofSplitMaximalTorus` give a pinning $q$ with inclusion $m$.

## Preserving the labels

`transportLabels` uses the square $f^{-1}m_E e^{-1}=i$ to apply
`LeviCoordinates.ofRootImage` to the base change of $q$. The differential
of $f^{-1}$ contains every given root vector in its image, since the
differential of $f$ supplies a preimage. Thus the full index set $R$ is
retained. For $\chi\in D.X$ the resulting weight is $L(\chi)\circ e$.
`restrictLabels` transports these coordinates back along the inverse of
`baseChangeRootDatumEquiv`. Its weight equivalence is base change of
characters, so the extended weight of $J(\chi)$ is exactly $L(\chi)\circ e$.

For $t\in T(l)$, `comparePoints` lifts the extended point through the
base change equivalence and maps it by $e$. Naturality for the inclusion
$m$ proves equality in $H(E)$. Base change and composition of character
values give the required equality for every label. This argument allows a
new choice of pinning over $l$ on the descended torus.
