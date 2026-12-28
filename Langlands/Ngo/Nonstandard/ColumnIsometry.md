# Fixed isometries on ambient Tate fibres

This module derives a version of the local comparison in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §7.4.7 and Proposition 7.7.4, using
one coefficient pairing on the ambient scheme. It separates the geometric
Tate spaces at two points from the choice of a local base for specialization.

Fix a prime $\ell$, a scheme $X$ with Noetherian underlying space,
points $x,y$ and a homomorphism $\varphi$ from a group $\Gamma$ to the
residue Galois group at $y$. For a natural transformation $\sigma$ from
the module fibre at $x$ to that at $y$, `IsFixedTransport` asks that
$\sigma$ transport geometric germs along a map of site points and that
its image on each module be fixed under the residue action through
$\varphi$. Only this restricted action is required to fix the image.

Let $g:Y\to X$ with $Y$ also topologically Noetherian, and let $o,t$ be
points on $Y$. Use comparisons of lifts from $x,y$ to $o,t$ with the
second fibre comparison respecting residue actions through $\varphi$,
where $\Gamma$ is now the residue Galois group at $t$. If local transport
of germs has image fixed for every residue action at $t$,
`ComparesLifts.fixed` transfers this property to `ambientTransport` by
conjugation and uses `ComparesLifts.transport` for the germ identity.
`capClassTransport_eq` identifies the resulting linear map in ordinary
degree $-1$ with the one used by the columns. This equality is naturality
for the comparison between ordinary cohomology and pullback.

For a coefficient module $T$ with pairing $b$, `IsTateCoordinate` at a
point specifies, existentially, a smooth connected commutative group of
relative dimension $d$ over an algebraically closed field of characteristic
different from $\ell$, a geometric Chevalley quotient by the affine part,
and linear identifications with the module fibre and the indicated
quotient space. The map to the latter agrees with the map on Tate spaces.
The fibre pairing for $b$ must give a Tate polarization in these
coordinates. For an alternating coefficient pairing, Chevalley exactness
and change of coordinates give `IsPolarizedResidueQuotient`.

`IsFixedTransport.split` takes two such geometric models with the same
$d$ and alternating $b$. In Tate coordinates, preservation of the two
forms follows from `condensedQbarPairing` for the specialization and
`condensedQbarGalois` for the action. The action on the generic abelian
quotient is the one induced from `IsPolarizedResidueQuotient`, restricted
through $\varphi$. Surjectivity gives its uniqueness. The geometric
Chevalley sequence supplies a section at $x$. For every linear section,
`geometricTateSpecialization` gives injectivity and a complement stable
under the descended action, and the fixed image property descends.

Finally `HasLocalTateCaps.of_ambient` assumes the exterior algebra actions
on all special rows and on the indicated generic row, together with a
section of the special quotient giving `HasIntermediateCaps` for the same
specialization and restricted group. Applying `HasLocalTateCaps.of_coordinates`
with the ambient module fibres and the preceding splitting proves the
local cap criterion.
