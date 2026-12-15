# Local bounds and continuation across divisors

These analytic lemmas in `Langlands.Analysis.Meromorphic` adapt the Baire and boundary arguments of `KPResidueContinuation` to a compact family of scalar evaluations. Their application is continuation of a finite linear combination of Whittaker integrals.

## Uniform bounds

`OffDivisorAt x P` means that on some connected open neighbourhood of `x`, the property `P` holds wherever a holomorphic function `d` is nonzero, with `d` nonzero somewhere on that neighbourhood. Finite conjunctions are allowed. Shrink to a common ball and multiply the functions, using the identity theorem to retain nonvanishing somewhere. For a scalar meromorphic function on the common domain `U`, the local denominator gives this property for local boundedness along `U`.

`JointBound F U x y` asks for a bound near `x` along `U`, uniform for the second variable in a neighbourhood of `y`. In `exists_joint_bound_test`, let `T z` be continuous linear functionals on a Baire space of vectors. Take the closed sets of vectors bounded by an integer under all `T z` for `z` in `U` intersected with a basic open set. A countable basis and Baire give a vector `a` outside all their frontiers. If `T z a` is bounded locally along `U`, one such closed set contains `a` in its interior. For any vector `v`, choose a small nonzero scalar `c` with `a + c v` in this interior. Subtract the estimate at `a` and divide by `|c|` to get a joint bound near `v`.

`JointBound.comp` permits continuous changes of input vector depending on both variables. Compact induction turns local bounds into a single bound on a compact set. In `compact_offDivisorAt` each spatial neighbourhood can have its own exceptional divisor. The finite union step combines these by conjunction.

## The identity theorem

`RegularOffDivisors M U` requires continuity on `U` and, locally off a divisor, local holomorphic representatives agreeing with `M` on `U`. It places no bound on pole orders. In `eqOn_zero_of_regularOffDivisors`, take a finite combination of such functions with holomorphic coefficients on a preconnected open region `Ω`. Suppose the combination vanishes on `U` in a nonempty open subset of `Ω`, where `U` is open dense. Let `S` consist of the points near which the combination vanishes on `U`.

At a closure point of `S` in `Ω` off the local divisors, take a ball with common representatives. The holomorphic combination vanishes on the open intersection with `S` by density of `U`, hence on the ball. Thus locally the boundary of `S` lies in the zero set of a nonzero `d`. In `closure_of_offDivisorAt`, glue zero on `S` to `d²` elsewhere. At zeros of `d` the glued function has derivative zero by the first-order estimate for `d²`. Elsewhere it is locally one of the two holomorphic functions. At a closure point the identity theorem gives vanishing on the connected neighbourhood, so `S` is dense there. Preconnectedness propagates membership in the interior of the closure of `S` throughout `Ω`. Continuity on `Ω ∩ U` gives the desired vanishing there.
