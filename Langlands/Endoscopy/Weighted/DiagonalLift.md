# Lifting interpolating sections at the twisted fibre

Fix a diagonal twist for an unramified quotient, a Levi chart with matching
actions, and regular interpolation data $A$. For a toral representative $X$
of an integral parameter and a natural number $N$, `jet_nonempty` produces a
`Jet` with $N+1$ coefficients for each generator. It uses rationality and
integrality of evaluation on the Levi quotient followed by
`exists_approximating_jet`. The jet records both the twisted Frobenius law
and the approximation bound for every section tuple with these coefficients.

`Jet.Sections` imposes the degree and equivariance conditions, the specified
jet, the split and auxiliary values and ambient regularity on the remaining
marked branches. If the pencil exponent $r$ exceeds one and
$r\,|D.I|<|k|$, `Jet.eventually_sections` gives such tuples in every
sufficiently large degree by applying the interpolation theorem to the
deck action. For every such tuple `Jet.rational_approx` proves rationality
of the local point by equivariance and gives the generator bounds at depth
$N$ by weakening the bounds at depth $N+1$.

Now take the twist for a scalar extension at an admissible unramified stage
$Q$ and prescribe the jet for the image of a lower representative $X$, at
$N=\operatorname{leviJetOrder}(S,n)$. Assume the lower parameter is integral,
$X$ satisfies `LeviJetDepth` at $n$, and the ambient Weyl order is a unit in
the lower separable closure. `Jet.existsUnique_lift` applies
`existsUnique_parameter_of_tameJet` to any tuple satisfying `Jet.Sections`.
It gives a unique upper parameter satisfying the joint conditions of
representation of the local point, integrality, agreement with the scalar
extension to quotient depth $N$, and existence of a unique toral
representative matching $X$ to depth $n$. The choice of interpolating tuple
can therefore be left open when specifying the local approximation.
