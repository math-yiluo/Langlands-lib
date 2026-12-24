# Continuous auxiliary and torus characters over the reals

Let $d$ be a real nonsquare, $E=\mathbb R[\sqrt d]$ and $T$ its norm-one
torus. For the auxiliary comparison in the elliptic example of Kaletha,
*Lectures on the Stable Trace Formula with Emphasis on SL₂*, Example 3.37,
we need smoothness in the real plane coordinates. The following criteria
are consequences of smoothness of continuous characters of units and
descent along the Hilbert map.

* `auxiliaryCharacter_smooth_iff` proves that a homomorphism
  $\rho:E^\times\to\mathbb C^\times$ is continuous exactly when its complex
  values belong to `RealSheets.smoothUnits`.
* `torusCharacter_smooth_iff` proves that a homomorphism
  $\theta:T\to\mathbb C^\times$ is continuous exactly when its complex values
  belong to `RealSheets.torusTests`.

An embedding of $E$ in $\mathbb C$ is bijective by equality of the real
dimensions. Choose one such equivalence `complexCoordinates`. The pullback
`inComplexCoordinates` of a continuous character by the inverse equivalence
is continuous, since the inverse is real linear and the topology on $E$ is
the vector space topology. By `Global.contDiffAt_unitsCharacterExtension`
the resulting character has a smooth representative at each nonzero complex
number. Compose it with the real linear map taking a pair of coefficients
to its image in $\mathbb C$. This gives a smooth representative on the full
unit domain. Conversely, smoothness there gives continuity after composition
with the continuous coordinate map on units. Inversion on the domain then
gives continuity of the inverse values as well.

Finally $h(y)=y/\bar y$ is a quotient map, so continuity of $\theta$ can be
checked on $\theta\circ h$. By `smoothUnits_hilbertMap_iff`, smoothness can
be checked on the same pullback. The first criterion applies to this character
of $E^\times$.
