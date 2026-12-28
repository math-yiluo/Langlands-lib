# A common discrete strip from invariant estimates at cofinal levels

The strip in Arthur, *A stable trace formula III*, §4, Lemma 4.1, pp. 44–45, bounds the real parts of infinitesimal characters. Here the conclusion concerns the grouped discrete slices of the three distributions. The argument derives the strip from growth estimates by using `UnitaryStrip` and `DiscreteStrip`. The motivation for the analytic inputs is Arthur, *A stable trace formula I*, §3, (3.3) and Proposition 3.1 on pp. 37–38 and the expansions (3.6), (3.11)–(3.16) on pp. 40 and 45–50.

## One level

`InvariantModel` at a level $M$ of a site consists of an `InvariantTuple`, archimedean operators preserving tests for each multiplier $g$, and the following hypotheses.

* At nonnegative radii the operator associated to a bounded multiplier acts on each discrete support representation by the Laplace transform at the chosen representative of its infinitesimal character.
* For each ambient tuple $f$ at $M$ the full invariant evaluations on its transforms satisfy `Multiplier.Estimate`.
* For this $f$ there is a single real width such that at each positive radius some `UnitaryTuple` satisfies `StripComparison`. This includes the bounds on proper inducing and weighted contributions, the level estimates and the trace identity on the diagonal.

`InvariantModel.pointwise` applies `UnitaryTuple.pointwise_discrete` to the last two hypotheses. It gives a pointwise growth estimate at positive radii for the projected discrete trace on the transformed tuple.

## From an adelic test to a common strip

Assume such models exist cofinally among the refinements of the base level. For any adelic test $x$, `realizes_of_invariant` uses `AdelicDiscrete.pair` to represent $x$ at a finite level. `DiscretePowers.eventually_input` gives a refinement with a lift to an ambient tuple. Choose a further refinement carrying a model and enlarge the tuple to it. The identity `transform_enlarge` at the zeroth power and the two identities `adelic_enlarge` show that the enlarged input still represents $x$. Apply the operators once and extend the resulting tests adelically. Their ordinary values are the projected discrete values at this level, so they inherit the pointwise estimate. The scalar law and `AdelicDiscrete.realizes_transform` give the required action on $x$. The choice of model can depend on $x$ and works simultaneously for all multipliers and radii.

`discreteStrip_of_invariant` assumes cofinality at every site, finite profiles at every nonnegative radius and preservation of bounded real parts under the label maps for proper endoscopic data. It applies `discreteStrip_of_estimates` to the adelic actions just constructed. For each fixed $x$ a single nonnegative bound works at every nonnegative radius on every $y$ obtained from $x$ by lifted scalar action at each radius. Above this bound on the norm of the real part, the trace, residual and endoscopic slices all vanish. The result concerns sums at a fixed label and permits cancellation within a slice. It leaves the construction of the invariant models and verification of the profile and label hypotheses explicit.
