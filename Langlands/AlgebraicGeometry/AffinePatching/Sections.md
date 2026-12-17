# Affine schemes via the small affine Zariski site

This module gives an internal form of the relative spectrum correspondence
for use in gluing affine schemes. For an object $X$ over a scheme $S$, write
$p_X$ for the structure map. The functor `coord X` on the opposite of the
small affine Zariski site assigns to an affine open $V$ the ring
$\Gamma(p_X^{-1}V,\mathcal O_X)$. Its map from the base rings is `scalar X`.
An arrow $a$ over $S$ induces `comap a` by pullback of sections. The equality
of inverse images is built into the definition using `appLE`, so these maps
compose contravariantly and preserve the structural maps.

Suppose $p_X$ and $p_Y$ are affine. Then maps $X \to Y$ over $S$ correspond
bijectively to natural transformations `coord Y ⟶ coord X` commuting with
`scalar`. To prove injectivity (`comap_injective`), restrict to the affine
charts on $X$ above all affine opens of $S$. On these charts the maps are
determined by the corresponding maps of rings (`chart_comap`). For existence
(`exists_comap`), take spectra of the components and compose with the chart
inclusions for $Y$. Naturality gives agreement on all smaller affine opens.
The locally directed open cover by inverse images of affine opens thus glues
these maps. Commutation with the structural maps ensures that the resulting
morphism is over $S$.

For affine $p_X$, `coequifibered_scalar` says that restriction along inclusions
of affine opens is a pushout of rings. This follows from the basic open test
in `WeilConjectures.Mathlib.AlgebraicGeometry.Sites.SmallAffineZariski`, since
inverse images of basic opens are basic opens in the affine charts. Conversely,
`realize` takes any such coequifibered map from the base rings and realizes it
up to isomorphism as `scalar P` for an affine $P$ over $S$. It uses the relative
gluing construction in that same module and the natural isomorphisms on
sections supplied there.
