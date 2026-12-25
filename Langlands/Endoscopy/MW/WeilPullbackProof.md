# Proof of the pullback laws

`weilPullback_spec` proves [`WeilPullbackStatement`](WeilPullback.md). The general facts about restriction of cocycles are proved first for an arbitrary equivariant map of integral representations.

`analyticPull_smul` evaluates both sides on a lattice element and applies equivariance for the inverse Galois element. Consequently precomposition carries a coboundary witness to one for the restricted cocycles. Two successive restrictions whose underlying module maps compose to the identity cancel by evaluation. Applying this twice with `LocalDuality.intertwiningInverse` proves bijectivity and recovers a coboundary witness upstairs.

`inducedMap_zero` factors the trivial morphism through the zero map between the two chosen geometric maximal tori. On underlying schemes this uses the unit identities. Every fundamental group element is represented by a cocharacter. Its composite with the zero map is zero and stays zero under the projection and comparison maps.

`weilPullback_spec` evaluates the two sides of each functor law on a Weil element and a fundamental group element. The identity case uses the comparison of a torus choice with itself. The composition case uses `algebraicFundamentalGroupFunctor`. The trivial morphism case evaluates a character at the identity. Finally `LocalDuality.cocenterClasses` with `LocalDuality.torusFundamental` gives an integral bijection of fundamental groups, to which the inverse argument applies.
