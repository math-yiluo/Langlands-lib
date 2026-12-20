# Integrability of the restricted unit

In Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4,
pp. 145–146, the centralizer integral (3) carries both a character and a
weight. To decompose this integral into covering classes one needs
integrability on the centralizer quotient. `RationalLie.RegularTorus`
records the algebraic hypotheses for this step. The Lie discriminant is
nonzero and the full element centralizer is represented by a maximal
torus. `RegularTorus.integrable` takes `ToralOrbitClosedStatement` as an
explicit hypothesis and applies it to precisely these data.

The analytic argument uses the closed orbit method of
`CentralProjection.LieFactorsProof`, here allowing an arbitrary locally
constant complex weight. For a continuous action of a sigma compact
group on a locally compact Hausdorff space, `closedOrbitEmbedding`
identifies the left quotient by the stabilizer with the closed orbit via
$g\mapsto g^{-1}x$. This map is continuous on the quotient. It is open
onto the orbit by the open mapping theorem for transitive actions on
Baire spaces, applied after inversion. Its fibres on the group are the
left cosets of the stabilizer.

Consequently the inverse image of the compact open unit is compact.
The weighted integrand is continuous and supported there, giving
`integrable_orbit_weight` for any locally finite measure. For the
rational Lie algebra, `integrable_lattice_weight` supplies local
compactness using a basis of the lattice, continuity of the rational
adjoint action, compactness and openness of the model lattice and
regularity of the compatible quotient measure.

Finally `locallyConstant_restrictedWeight` shows that the restriction
of the product of a character and a weight to a continuously mapped
group descends to a locally constant function on the stabilizer
quotient. The character is trivial on the level and the weight is
right invariant there, so their product is constant on right cosets
of the open inverse image of that level.
