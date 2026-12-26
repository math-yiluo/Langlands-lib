# From maximal integrals to positive chains

In the nonarchimedean reduction of AGIKMS v3, §§2.1–2.3, a maximal comparison can be computed by induction in stages inside a larger Levi. The continued operators for a positive line are constructed separately. This module connects the two constructions at parameters of convergence.

`IntegralLift.Maximal` requires an operator realizing the integral for the given lift and additive Haar measure, with `MaximalInput` for the given source functional, target functional and coefficient. The witness can be produced by a one-step reduction or a compact test. `Maximal.input` uses uniqueness of weak integrals on a smooth inducing representation to transfer this input to any other realization in the same coordinates.

`WallData.ChosenLift.maximalIntegral` produces such a witness from the inner radical integral at the identity, the prescribed mass for its Haar measure, the two outer Jacquet descriptions and the coefficient equation on the inner induction. The ambient operator is the map obtained by induction in stages. The proof uses `intrinsicStep`, so the integral and the coefficient both refer to this same map.

`PositiveStep.initial_near` uses openness of the simultaneous convergence domain and the positive direction. For every sufficiently large natural parameter \(q\), all parameters in a punctured neighborhood of \(q\) belong to that domain. `integrates_second` identifies the second continued map there with the returned pair integral based at the middle parabolic, using the identity shift and the exact equivalence of the middle inducing actions.

`single_convergent` starts a chain with the total integral of the first move. `snoc_convergent` appends a move from the middle action, with target functional pulled back through the representative alignment. The maximal input in each case need only be available within the initial region near all sufficiently large natural parameters. Intersecting these eventual conditions with those for the prefix gives the chain for the longer word. This leaves the analytic comparison on each maximal inner induction as an input.
