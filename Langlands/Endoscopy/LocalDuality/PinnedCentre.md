# The pinned fixed centre in torus coordinates

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§1.6.1–1.6.4,
pp. 15–16, takes the components of the Galois-fixed centre of the
complex dual group. `PinnedCentreStatement` relates this description to
characters of the algebraic fundamental group. It assumes the torus
comparison `TorusFundamentalStatement` and its geometric kernel calculation
`MaximalTorusQuotientStatement`.

Fix a connected reductive group G over F, a separable closure K and
`GaloisPinningData` d whose torus is maximal over F. The construction
`GaloisPinningData.ofSplittingField` supplies such data for a maximal
torus split over K. Here F and K are in `Type 0`, as are the lattices
of the pinned complex realization. `pinningDatum d` uses the actual
geometric character and cocharacter lattices of the torus, the given
reduced root datum and its base. `pinningStar d` is the based star
action on that datum.

For a based datum D and based action s, `pinnedFixedCentre D s` consists
of complex points of the dual torus trivial on every coroot and fixed by
the induced based action. The topology is induced by evaluation at every
cocharacter, and `PinnedComponents` takes the quotient by the connected
component of the identity. `PinnedSectionCriterion` identifies the fixed
point condition on the coroot annihilator with invariance of the
corresponding section of the scheme-theoretic centre under the pinned
automorphisms. It uses `Ngo.dualCentreSections` and `Ngo.dualPointAction`.

`IsPinnedComparison` includes this criterion. It requires a unique group
isomorphism from the fixed characters of an integral representation to
these pinned fixed points, with prescribed coordinates, continuous in both
directions and inducing a unique isomorphism on components compatible with
both quotient maps. In `PinnedCentreStatement` the representation is the
Galois module of the algebraic fundamental group of G and the coordinates
are precisely `fixedCentreRestriction` along the given torus inclusion.

The mathematical basis of the comparison is surjectivity of the
cocharacter projection with kernel the integral coroot span. Pullback
identifies the characters of that quotient with the full coroot
annihilator. Each evaluation on the quotient can be taken on a lift, so
the inverse on characters is continuous. The star action differs from
the torus action by a Weyl correction, which acts trivially on the
annihilator by `Endoscopy.dualCentreStatement`. The identification with
central sections uses `Ngo.dualPointAction_section`. The result stated
here is geometric and can be used with `TorusRestrictionStatement` over
a local field to evaluate the induced map on components.
