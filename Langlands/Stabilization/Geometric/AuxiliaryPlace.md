# Full auxiliary tests at a finite place

Arthur, *A stable trace formula III*, §3, pp. 28–30 and 39–41, uses a local factor on a supplementary group in the construction leading to (3.12′). This module supplies a sufficient support criterion for representing such a factor in the measured product formalism. It takes the local groups, isomorphisms, central comparisons and the support estimates on the auxiliary extensions as inputs.

Let $v$ be a finite place in $V$. For each global component $i$, `GlobalCentralTorus.factorProjection` first transports the height from the component indexed by the localization of $i$ to the base change of $i$. It then evaluates on global rational characters and projects away the central directions. The comparison of the two local heights and the finite part of the adelic height gives `factorProjection_height`.

`LeviMeasuredPlaces.auxiliaryLocal` applies `ComponentComparison.pull` to a family of tests in full valuation coordinates, one per local component. Suppose the topological support of each test over any compact set of projected heights downstairs is contained in a compact set times the lifted centre. For each $i$, require that the kernel of `factorProjection` lie in the kernel of the composite of the downstairs map with the given height projection. Then `pull_support` transfers the estimate to the global height modulo central directions. Applying this to every $i$ proves `auxiliaryLocal_projected`.

If the measured orbital rows of this local test agree with the regular values of a given quotient class, injectivity of regular values identifies the class. Thus `rowSupported_of_auxiliary` obtains the required supported representative. There is no assertion here that the orbital rows match or that a comparison exists.
