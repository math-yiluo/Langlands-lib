# A common neighbourhood for ordinary and twisted sections

The local construction is motivated by the submersion argument in Clozel, *The fundamental lemma for stable base change* (1990), printed pp. 292–293. Here the two test functions must cover every rational class over the same nearby stable classes.

A window is a compact open neighbourhood of the identity in the ordinary centralizer. The translates of its powers must be regular elliptic and pairwise distinct up to stable conjugacy. The open power chart and `exists_similitudeRegularSectionAt` permit shrinking to such a neighbourhood at a finite place. The transporter condition of that section gives equality of the powers, and injectivity in the chart gives equality of the parameters. Its power image is itself a window for exponent one and defines exactly the same stable region.

For the ordinary and twisted fibres, the rigidity results of `SimilitudeRigidNorm` give the hypotheses for local openness, using `SimilitudeRigidTwist` for the cyclic action. The theorem `SimilitudePatchWindow.test` chooses a compact open set of conjugators and applies `exists_similitudePatchTest` with the resulting open boxes.
