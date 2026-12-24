# A properness premise using the neutral norm

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 4.8.2(2)
and Lemma 4.8.4, uses the abelian neutral part of the Picard stack of the
normalized group. For the rank computation in §4.9.3 the relevant
hypothesis in Lemma 4.8.4 is that the fixed torus of the component
stabilizer is finite and unramified. This formulation separates the two
geometric inputs for the **ordinary group of fppf classes**.

* `UnframedPicardPremise` asks for a smooth model of these classes with
  the torsor product law when the groups of global sections on all tests
  embed naturally into a finite étale group.
* `NeutralNormPropernessPremise` asks only for properness of the neutral
  component of any such model of the normalized group. The setting is
  a smooth proper geometrically connected curve over an algebraically
  closed field and a finite flat surjective cover by a smooth proper
  integral curve. The group is the fixed part of the induced action on
  a power of the restriction of units. It must be smooth affine, have
  finite étale sections, and admit a `PowerCoordinates.NeutralNorm`.
  The latter includes smooth norm and difference maps onto the indicated
  neutral groups with their fppf quotient properties.

The second premise is a general geometric input motivated by the normalized
cover description. Its full generality is additional to the cited cameral
case. Neither premise is proved here. Compared with `NormalizedPicardPremise`,
the norm presentation and smoothness are supplied directly, so the order of
the entire acting group need not be assumed invertible. This allows a
presentation obtained by controlling geometric inertia.

`NeutralNormPicardStatement` applies these two inputs to the actual
`SplitComponent`, its deck action and the cameral action on cocharacters.
Given `CurveProperties`, the finite unramified fixed torus, the neutral
norm presentation and the smooth affine fixed group, it gives finite
étale sections on all test families and a smooth unframed Picard model
with proper identity component.
