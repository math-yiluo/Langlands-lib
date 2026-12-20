# The global Kottwitz group of an elliptic maximal torus

For a number field $F$, let $T$ be a maximal $F$-torus of a connected
reductive group $G$. A strongly regular elliptic element gives such a torus
by taking its full centralizer. The construction uses the torus inclusion,
so it also applies without choosing an element.

## The three dual groups

`AlgebraicFundamentalGroup.Choice F G` contains the inclusion, its maximality
and an actual simply connected cover of the derived group. The cover predicate
includes connected reductivity of $G$. Write $T_1$ for the preimage of $T$ in
this cover, `a.scTorus`. The map $u:X_*(T_1)\to X_*(T)$ is `a.corootMap`
over $\overline F$ and the projection onto its cokernel is `a.projection`.
The identifications of Kottwitz (1984), §7.7, pp. 631–632, give
$$
1\longrightarrow Z(\widehat G)\longrightarrow\widehat T
\xrightarrow{u^*}\widehat T_1\longrightarrow1.
$$
Indeed, characters of $X_*(T)$ trivial on the image of $u$ are precisely
characters of the quotient. Injectivity of $u$ (`Choice.corootMap_injective`)
and divisibility of $\mathbb C^\times$ give extension of characters.
This description allows a disconnected dual centre. In the simply connected
derived case of Kottwitz (1986), §6.5, p. 382, $T_1$ is the torus in the
derived group and $Z(\widehat G)$ is dual to $G/G_{\rm der}$.

`torusAction`, `centreAction` and `scAction` are the actions on the three
integral character modules of the complex groups, computed by transport of
actual cocharacters and passage to the quotient. `fixedDual` takes fixed
points of the contragredient action on complex characters. `Components`
uses the complex topology induced by evaluation on the lattice.
`centreInTorus` and `fixedToSc` pull characters back along the projection
and $u$, respectively, on these fixed points. `toScDual` is the latter
pullback before taking invariants.

## Local lifting and components

`IsEllipticTorus` expresses the vanishing of
$X_*(\widehat T_1)^\Gamma=\operatorname{Hom}_\Gamma(X_*(T_1),\mathbb Z)$
used on p. 395 of Kottwitz (1986). Under this condition $\widehat T_1^\Gamma$
is finite, so its points identify with their components. In these coordinates
`kottwitzGroup` is
$$
\mathfrak K(T/F)=\{s\in\widehat T_1^\Gamma\mid
\forall v,\quad s\in u^*(\widehat T^{\Gamma_v})\}.
$$
`liftableAt` takes the preimage of the local image under the inclusion of
global fixed points. `PlaceEmbeddings.standard` selects the decomposition
maps at all finite and real places. Complex places impose no condition since
the absolute Galois group is trivial and $u^*$ is surjective. The local lift
criterion implements the local triviality of the connecting class of §4.6,
p. 379. For any lift $t$ of $s$, the cocycle $t^{-1}\sigma(t)$ is a local
coboundary precisely when multiplication of $t$ by a central point gives a
local fixed lift. Outside ellipticity the Lean subgroup still records points,
whereas §4.6 takes components. `torusToKottwitz` uses a global fixed point
itself as the lift at every place.

`KottwitzGroupStatement` states finiteness of the fixed points of
$\widehat T_1$, bijectivity of their component projection, finiteness of
all three terms following $1$ below and exactness up to and including
$\pi_0(\widehat T^\Gamma)$ in
$$
1\longrightarrow\pi_0(Z(\widehat G)^\Gamma)
\longrightarrow\pi_0(\widehat T^\Gamma)
\longrightarrow\mathfrak K(T/F).
$$
The maps are specified on representatives. This is the initial segment on
p. 395. In the sequence of Kottwitz (1984), Corollary 2.3, the preceding
term $X_*(\widehat T_1)^\Gamma$ vanishes by ellipticity. The module states
this result and leaves the connecting map to global cohomology separate.

## Sources

- Kottwitz, *Stable trace formula. Cuspidal tempered terms* (1984),
  `kottwitz-1984-cuspidal-tempered-terms`, SHA-256
  `d455f209214e1ffe160042d45456a441edced95587468b4dab118a81e10e3856`,
  (1.8.3), p. 616, Lemma 2.2 and Corollary 2.3, pp. 616–617, §7.7, pp. 631–632.
- Kottwitz, *Stable trace formula. Elliptic singular terms* (1986),
  `kottwitz-1986-elliptic-singular-terms`, SHA-256
  `149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`,
  §§4.2 and 4.6, pp. 378–379, §6.5, p. 382, and §9.6, p. 395, exact
  sequence between (9.6.4) and (9.6.5).
