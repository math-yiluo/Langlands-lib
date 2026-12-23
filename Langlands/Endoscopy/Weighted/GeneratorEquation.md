# Descent from a solution with prescribed invariant coordinates

`ScalarDiagram.NearbySolution` means that the local equation holds at an
upper parameter having a toral representative matching the lower vector
at the specified depth. The parameter need only lie in this neighbourhood
of the canonical lift.

## From basic invariants to a matching parameter

Let \(b\) be integral with toral vector \(X\), let \(n\) satisfy
`DiagramDepth`, and let \(R\) be a scalar diagram over an unramified
stage \(Q\). Assume that the ambient Weyl order is invertible. Use a
Levi quotient chart compatible with the action and a finite coefficient
field in the upper field. Suppose a rational quotient point \(a\) agrees
with the point of \(QX\) to order \(|W_S|^2n\) on the basic invariants.

`existsUnique_equation_of_tameJet` gives a unique regular parameter \(c\)
representing \(a\) with the following properties.

* It is integral and has the prescribed invariant jet.
* The equation in \(R\) holds at \(c\) if and only if it holds at the
  canonical lift of \(b\).

`existsUnique_parameter_of_tameJet` gives the parameter and a matching
vector. The equivalence follows from `equation_iff_of_match`. For its
valuation hypothesis, transport the finite coefficient field through the
inverse isomorphism of separable closures and apply `RootJetDepth.weyl_orders`.
Uniqueness already follows from representation of \(a\). Its discriminant
is the Levi root product at a regular vector, hence is nonzero, and tameness
gives regular fibres. Consequently `nearbySolution_of_tameJet` also accepts
an equation proved at any regular parameter representing \(a\).

## From upper solutions to the original equation

`equation_of_nearbySolution` transports a nearby solution to the canonical
lift in positive characteristic, using the prime field for the valuation
condition. `equation_of_nearby_stages` then applies `equation_of_large_stages`
to these canonical lifts. The upper degrees are one modulo the quotient
group order, the diagram period and a further positive modulus. Only stages
above a chosen residue bound with `InfinityCartan` enter this hypothesis.

`standard_of_nearby_stages` reduces `StandardLocalIdentity` to producing
such solutions under its hypotheses for each integral parameter, toral
representative and positive diagram depth. To apply the reduction it
chooses a representative and uses `eventually_diagramDepth` to choose a
positive depth. The extra modulus and residue bound may depend on these
choices. The existence of the upper solutions remains a hypothesis.
