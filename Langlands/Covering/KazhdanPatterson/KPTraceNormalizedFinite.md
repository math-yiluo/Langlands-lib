# Prescribed central measures and test multipliers at selected finite places

Fix a component of a trace cover at a finite place with local field $F$. Write $d$ for `kpCenterDegree` in rank $r+1$, $q=n/d$, and $b=n d/|d|_F$. The positive number $b$ is `finiteMultiplier`. The condition `FiniteMeasures` prescribes the measures $m,p$ on the linear and covering centres in the restricted product coordinates. The linear measure $m$ is the scalar image of $\mu_Z$. The measure $b p$ is the transport of a covering central Haar measure satisfying `CoefficientMeasure` relative to $\mu_Z$. The lemma `exists_finiteMeasures` constructs such a pair of Haar measures.

`NormalizedFiniteStatement` asserts the following two properties of this choice.

* The pushforward of $p$ under `kpTraceCentreProjection` equals the pushforward of $m$ under $z\mapsto z^q$. This is `kpTraceProjectedCentre`.
* For compatible global central characters with the specified local restrictions, the multipliers $1,b$ give `ScaledPair` for a matched test pair with the supercuspidal condition switched off, or for an integral pair with it switched on. Thus all allowed removals retain the local test conditions with the supercuspidal requirement switched off.

## Proof

A homeomorphic group isomorphism transports Haar measure on the centre. Applying this to the finite twisting equivalence and dividing by $b$ constructs the covering measure. `projected_scaled_centre` compares the pushforwards using the commutation of the equivalence with projection, the scalar embedding with powers, and `project_coefficientMeasure`. Its factor $b$ cancels the division used in constructing $p$.

`projected_average` moves the multiplier $b$ from the covering test to the measure. Changing coordinates and using genuineness then removes the anti-genuine projection inside the central average. The scalar embedding identifies the ordinary average with the average on field units. `finite_scales` uses these identities to express finite matching in the restricted product coordinates. Finally `normalizedFinite` uses `normalizedMatch` for both kinds of input and the preservation of matching under removals.
