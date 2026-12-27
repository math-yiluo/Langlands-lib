# Compact height lifts for the connected comparison

Arthur, *The endoscopic classification of representations*, §3.2, pp. 134–135, gives the connected identity (3.2.3) at fixed radius. Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, II, X.5.8, pp. 1216–1217, use subtraction of proper endoscopic contributions for the stable discrete distribution. `HeckeHeightReadStatement` relates the two presentations at a quasisplit site, under hypotheses on the ordinary spectral comparison and the test maps. The height lift below is an internal construction for passing between the test spaces.

## A central projection with compact representatives

Fix the selected component of a site. `HeckeComponent.Height` chooses real inner product coordinates \(V\) on its space of heights and a continuous unitary character \(\chi\) of \(V\), possibly trivial. `coordinates` takes the ordinary homeomorphism from norm-one points times \(V\) and transports it along the component isomorphism. Write \(g(n,x)\) for its value at \((n,x)\).

For a norm-one test \(k\), let \(b\) be the smooth bump of inner radius one and outer radius two about zero, normalized to integral one for volume on \(V\). Define
\[
  (\mathrm{spread}\ k)(g(n,x))=\chi(x)^{-1}b(x)k(n),\qquad
  (\mathrm{average}\ \varphi)(n)=\int_V\chi(x)\varphi(g(n,x))\,dx .
\]
`compact` bounds the support of the extension by the image of the product of the two compact supports. In `average_spread` the character cancels and the integral of the normalized bump times the fixed vector \(k(n)\) equals \(k(n)\).

`OrdinaryChart.HeightRead` assumes adelic smoothness, open left finite level and finiteness of the two archimedean compact types for these extensions. It also requires the following compatibility for every chart test. If its average equals a norm-one test \(k\), restricting its `read` value must give the central projection of \(k\). This condition concerns projected values and allows several representatives of the same test.

`Lifts H f φ` asks for a norm-one test with average of \(\varphi\) equal to that test and central projection equal to the restriction of \(f\). Such a norm-one representative exists by membership of the restriction in the projected space. `HeightRead.exists_lift` uses its spread. For any lift, `project` and `extend_of_project` identify the zero extensions of `read φ` and \(f\).

## Value at a radius and sum over radii

With `D.Covers R`, at each site with a principal presentation and each \(t\geq 0\), the first conclusion gives `Principal.Identity` and `AtComponent` for every test. This includes matching representatives, vanishing outside the active list at a level, extension by zero off the designated component and a level covering any prescribed finite set of places. The finite-level identities include the slices by parameter labels.

For a linked family of ordinary charts and a quasisplit site satisfying `HeightRead`, one compact lift works for all radii. `Linked.stable` uses the proper links and the coverage inputs to identify the residual with the stable coefficient evaluation. `onProjection` uses `heckeDictionary` for the invariant distribution. Equality of the extensions transports both evaluations to \(f\). Thus `OnProjection` records the trivial ordinary automorphism and character, the shell sum of `traceAt` and its value `piece` at every nonnegative radius, and the corresponding residual value `atSize`. It gives `HasSum` over all nonnegative radii for the invariant values to the full spectral trace and for the residuals to `stableDiscrete` on the lift. `OnProjection.independent` applies uniqueness of each sum to two lifts, even if they use different norm-one representatives.
