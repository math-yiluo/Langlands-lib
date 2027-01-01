# Cuspidal comparison on the elliptic transfer domain

Fix a nonarchimedean local family in characteristic zero, row laws and
family compatibility. `domainCusp` consists of the classes in the elliptic
transfer domain whose normalized constant terms vanish for every proper
source Levi. `domainProjection` projects the simultaneous transfer on this
domain to its elliptic coordinates.

For a given proper occurrence, two classes in the transfer domain with
the same constant term have equal transferred coordinates there. Indeed,
`simultaneous_generic` gives the lower equations on dense open sets for
both coordinates. Stable local constancy and density give uniqueness by
`GenericSolution.unique`. Comparison with zero gives vanishing whenever
that constant term vanishes. In particular `domainProjection_cuspidal`
maps `domainCusp` to the stable cuspidal subspace with top symmetries.
Relevant restrictions vanish by this comparison, and irrelevant
restrictions and symmetry follow from simultaneity.

`domainCusp_image` proves equality of this image with the stable cuspidal
target under `Diagram.LocalComparison`. The gluing theorem supplies one
cuspidal source test satisfying all regular equations for the prescribed
tuple. These very equations place its class in the elliptic transfer
domain. Uniqueness at each elliptic coordinate recovers the tuple.

Independently, `domainCusp_detect` uses `Diagram.EllipticInversion` to
show that a class here with zero elliptic projection is zero. All regular
matching sums on a representative vanish. The finite inverse formulas
therefore give zero orbital values on the detecting set, which suffices
for a cuspidal class. `domainCuspEquiv` combines the two assertions as a
linear equivalence and `domainCuspEquiv_apply` identifies its forward map.

This is a version of the cuspidal step of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, I.4.11(i)–I.4.12,
pp. 95–101. It requires no individual existence theorem for either level.
It leaves open whether all cuspidal classes belong to this domain, and
assumes the local comparison and inversion inputs for the equivalence.
