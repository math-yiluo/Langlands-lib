# Normalizing integrals for ratios of compact lifts

Fix a parabolic pair \(S\) and a Hilbert representation \(\sigma\) of its
zero Levi. For each compact label \(i\), write \(a_i\) for its lift and
\(p_i\) for transport of the twist. The lift from \(i\) to \(j\) uses the
representative \(a_j a_i^{-1}\). `RatioFamily` takes the transported
inducing datum at \(i\), with base twist \(p_i(0)\). `evaluate` evaluates
at \(p_i(t)\) and identifies the resulting target with the induced model
at \(j\) for \(p_j(t)\).

`RatioIntegral` records a quotient measure with its finiteness and
transformation properties, opposite representatives, a continuation of
the smooth integral, and a meromorphic scalar multiplier. `Normalizes`
requires agreement of the proposed family with the scaled continuation
as meromorphic families, continuity at its regular points and regularity
at all imaginary twists. For unitary inducing data `Normalizes.unique`
uses transitivity of meromorphic agreement and specialization to identify
two such families at every imaginary twist.

For a triple \(i,j,k\), `Compatible` requires a product chart transporting
the two measures to the direct measure and the scalar factorization
\(c_{ik}(s)=c_{ij}(s)c_{jk}(p_{ij}(s))\) on a nonempty open set.
Here \(p_{ij}\) transports twists along the ratio lift. These are inputs.

Suppose the middle label lies between the endpoints in the root
arrangement, the inducing representation is unitary and the transported
representations at \(j,k\) are admissible. `Compatible.join` constructs
a normalization of the direct integral from normalizations of the two
factors. Transport the source of the second family and its integral by
`ratio_act` and `ratio_parameter`. The between condition rules out root
cancellation, so `Product.normalizedBy_join` applies. The equality with
the composite of the evaluations follows from `ratioOperator_comp`,
including at points where this chosen family carries no regularity
assertion. `Compatible.comp` uses uniqueness to replace this direct
family by any normalization at imaginary twists. These constructions
specialize the smooth integral product and continuation arguments to
the common parameter space of a gallery.
