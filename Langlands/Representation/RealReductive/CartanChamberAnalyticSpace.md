# Analytic extensions of chamber numerators

`Langlands.Archimedean.exists_analyticSpace_of_cartanRadialEquations` combines the radial part calculation of `CartanRadialChamber` with `CartanRadialAnalyticSpace`. It is an internal consequence of these results.

Fix a split complex Cartan with real regular sorting element, sorted weight basis, shift $\rho$, additive slice $\chi:F\to G$ and identification $e$ of its complexified tangent space with the Cartan. Assume every invariant in the symmetric algebra for the given finite group action has a central preimage under `cartanRadialSymbol`. Fix scalar eigenvalues on the enveloping centre.

One finite-dimensional complex space of globally real analytic functions on $F$ then serves all base points $b$, initial eigenvalues $a$, open sets $V$ and functions $\Theta$ satisfying the following hypotheses.

* On $b\chi(V)$ the adjoint fixes the Cartan and acts on the basis by `cartanSliceTwist`. A twist equal to one has zero real sorting weight.
* At every such point $\Theta$ agrees locally with a smooth compact test invariant under conjugation near that point and satisfying the specified central equations there.

For each choice, one member agrees with
$$
\operatorname{cartanChamberDenominator}(B,\rho,e,a,x)\,\Theta(b\chi(x))
$$
at every $x$ with $[0,x]\subseteq V$.

## Proof

Choose one central preimage for each invariant, assigning it the eigenvalue of that preimage. Only these invariant values matter. A basis identifies the symmetric algebra with a polynomial algebra in finitely many variables. The real-linear symbol sends $v$ to the degree-one generator corresponding to $1\otimes v$. Thus the general finite-dimensional space can be chosen before the base point or twist.

Local agreement with test functions makes the numerator smooth on $V$. Form its section of smooth germs. The identity `rightEnvelopingSliceEvaluation_center_mul_denominator_at` transfers each chosen central equation to the corresponding invariant differential equation on the section. Section evaluation differentiates by the degree-one symbols, so `exists_analyticSpace_of_invariant_radial_eigen` applies. Evaluation at the endpoint recovers the numerator.
