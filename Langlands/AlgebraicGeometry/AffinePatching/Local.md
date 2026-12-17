# Local tests for affine schemes over a base

For a scheme $S$, `Covers C` means that each point of $S$ has an affine
open neighbourhood satisfying $C$. This formulation allows a test that
uses a local choice of equation for a divisor. All maps below use the
relative coordinate rings of `AffinePatching.Sections`.

* For $X,Y$ affine over $S$ and $a : X \to Y$ flat over its target,
  `flat_comap` gives flatness on the inverse images of every affine open of
  $S$ by the definition of flatness. In `flat_of_local`, flatness of the
  coordinate algebras of $X$ on a cover implies flatness of $X \to S$.
  The restrictions are isomorphic to the spectra of the given ring maps.
* For a map $a$ between affine schemes over $S$, `isIso_of_local` tests
  whether $a$ is an isomorphism on such a cover. The map is itself affine,
  so the usual affine criterion applies above each open in the cover.
* Given affine $X,Y$ over $S$, a pullback $Z$ over $S$ yields pushouts of
  coordinate rings on all affine opens (`isPushout_comap`). Restrict the
  pullback to the inverse images of the open and apply the affine
  pullback theorem to global sections. The top-open isomorphisms identify
  these maps with the desired maps on sections. Conversely, when $Z$ too
  is affine over $S$, pushouts on a covering family imply that the square is
  a pullback (`isPullback_of_local`). Compare $Z$ to the canonical pullback.
  Its comparison map is an isomorphism by the preceding local test, since
  both rings solve the same pushout problem on each open of the cover.

These criteria are internal consequences of the affine correspondence
and Zariski locality, used to pass from ring patching to scheme patching.
