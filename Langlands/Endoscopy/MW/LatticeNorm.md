# Geometric norm coordinates from an invariant lattice

Mœglin and Waldspurger, vol. 1, I.1.5, p. 9, identify the endoscopic
torus with the quotient of the pinned source torus by the image of
$1-\theta$. Sections I.1.6–7, p. 10, give the root formula and apply it
to the centre. `LatticeNorm` takes the resulting integral character
identification as input, along with split pinnings $P,Q$ and a source
origin $e$ at which the twisted adjoint action preserves $P$.

Over an algebraically closed field, `LatticeNorm.chart` constructs a
`SimultaneousTransfer.NormChart` with target twist and origin both the
identity. It uses `TwistedTransferFactor.torusQuotient` for the morphism
$\xi$, surjectivity on geometric points, and the kernel consisting of
$s\theta(s)^{-1}$. These are coordinates over the geometric field. No
rational point of a descended target space is chosen.

In characteristic zero `LatticeNormStatement` characterizes $\xi$ uniquely
by its pullback on characters, states $\xi\circ\theta=\xi$, and deduces
Weyl compatibility if the map of lattices intertwines each target
reflection with a source Weyl element fixed on root permutations.

For **any** geometric norm chart, `LatticeNorm.OrbitRoots` asks that each
target root pull back to a source orbit sum or twice such a sum. Here
`TwistedTransferFactor.orbitRoot` sums over distinct roots in the pinned
orbit. The last implication gives `RootCentre.PullsRoots`, the integral
root lattice condition for restriction to centres. It uses only this
consequence of the root formula, with no assertion about which orbits
occur or their types.
