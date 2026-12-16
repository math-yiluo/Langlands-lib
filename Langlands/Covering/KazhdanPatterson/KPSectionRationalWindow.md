# Recovering local star matching from rational elements

Fix a number field $K$, a finite place $v$ and a matrix $x$ in $\mathrm{GL}_r(K_v)$. `HasKPSectionRationalWindow x p` means that there is a finite set of places containing $v$ and a tuple in the product of the local groups, with component $x$ at $v$, such that every rational matrix whose diagonal image is sufficiently near the tuple satisfies $p$. This allows joint local conditions, including conditions at infinite places.

`HasKPSectionRationalWindow.frequently` proves that if $x^n$ is regular semisimple then every neighborhood of $x$ contains the localization of a rational element $g$ satisfying $p$ with $g^n$ regular semisimple. Projecting to the component at $v$ is continuous, and regular semisimplicity of the power gives an open condition there. Weak approximation in `kpNumberField_denseRange_generalLinear_map_pi` gives a rational point subject to both conditions. Regular semisimplicity descends by `TraceFormula.isRegularSemisimple_of_baseChange`.

## Matching in the original field

For an identification `P` of the original cover with the factor at $v$ as in `KPSectionPlaceEquiv`, transport the two tests by precomposing with the inverse group isomorphisms. The equality on stars follows from `P.map_star`.

* `KPSectionPlaceEquiv.transport` carries matching at all regular powers into the completion by `kpStarOrbitalMatch_transport`.
* `KPSectionPlaceEquiv.identity_of_rational` concerns Schwartz–Bruhat tests and a fixed element with regular power in the original field. Assume that the transported tests match with one nonzero invariant regular quotient measure at each localization of a rational element satisfying $p$ with regular power. Given a window at the image of the fixed element, the preceding approximation produces such points arbitrarily close to that image. The inverse group isomorphism is continuous, so `hasKPSectionMatchedMeasure_pullback` gives matching for one such measure arbitrarily close to the original element. The conclusion for every regular right-invariant measure follows from `kpHeckeIntegralIdentity_of_frequently`.
