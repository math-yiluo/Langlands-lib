# Exponential germs on the full Cayley Levi

Let the ambient group be connected. For a real Cartan root triple whose
inverse Cayley Cartan is compact, take a parabolic pair with split part
equal to the noncompact part of the original Cartan. The zero Levi has a
compact Cartan $B$ obtained by intersecting with the original Cartan.
`wallLeviParameterCharacter` evaluates the infinitesimal character on the
zero Levi using the form `wallLeviForm` on $B$.

For a wall series with finite extension quotient and a regular character
function, `hasCartanExponentialGerms_of_wallLeviSeries` gives a finite
exponential expansion of its normalized character near every regular
point fixing a theta-stable Cartan pointwise, in the chart of that Cartan.
Each exponent represents `wallLeviParameterCharacter`.

This is a consequence of the component formula in `CayleyLeviGlobalCharacter`.
The compact Cartan forces the split Lie component to vanish, so the
connected discrete series in the formula satisfies the full-slice hypothesis
of `hasCartanExponentialGerms_of_discreteSeries`. The zero Levi is of inner
type by descent from the ambient group. Thus `HasCentralComponentSum.hasCartanExponentialGerms`
transfers the expansions to the full zero Levi. To identify their common
infinitesimal character, `cartanSliceParameterCharacter_form` expresses the
connected compact parameter in Cartan slice coordinates. The lemma
`componentCharacterPullback_cartanSlice` applies
`representsCartanCharacter_identityComponent` and cancels the two inverse
changes of Cartan coordinates on the parameter.
