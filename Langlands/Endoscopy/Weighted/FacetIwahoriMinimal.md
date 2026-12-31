# The chart of the centralizer of the maximal split torus

Fix a maximal split torus $A$ in the geometric torus of a chart $C$. The
minimal Levi is $Z_G(A)$. `Chart.Realizes.exists_minimalChart` constructs
its chart and an embedding with the following properties.

* The geometric chart torus factors through the centralizer. Indeed, after
  base change the inclusion of $A$ factors through this commutative torus.
  The all-test centralizer commutes with base change, so the required
  factorization on geometric points follows.
* Choose a generic cocharacter of $A$. Its dynamic centralizer represents
  the full torus centralizer and is connected reductive. By
  `Chart.InApartment.mem_centralizer_iff`, the Lie algebra consists of the
  toral part and the root spaces with zero pairing. The nonzero root
  restrictions are relative roots, so genericity and
  `Chart.Realizes.mem_minimalRoots_iff` identify the surviving roots with
  `Transport.minimalRoots`. These properties give a subsystem to which
  `subsystemChart` applies.
* The original maximal split torus lifts through the closed embedding.
  Compatibility of the chart torus points and cancellation along the
  embedding put this lift in the restricted chart, proving `MaxApartment`.
* The infinite-field comparison `normalizerPointsInfiniteField` identifies
  the range on rational points with the centralizer of the rational points
  of $A$ in $G(F)$.
