# Evaluation and bounds in the Fréchet space of uniform growth

`weightedOneCLM` expresses the zeroth order part of the uniform growth
topology as a continuous linear map to the Banach space of bounded
functions on the cover. The image of \(f\) at \(e\) is
\(f(e)/\|\pi(e)\|^R\), since the unit of the enveloping algebra acts by the
identity. The weight is positive for a matrix representation of positive
size. Composing with evaluation on bounded functions and multiplying by
the weight gives the continuous linear evaluation `evalCLM`.

For a family of functions tested by all continuous linear forms,
`exists_bound_weightedOne` bounds the weighted supremum norm on a compact
parameter set where the tests are continuous. Each test composed with
`weightedOneCLM` is bounded there. Banach–Steinhaus applied to the
corresponding elements of the double dual then bounds the norm of the
images. `exists_bound_toFun` multiplies this bound by a bound for the
weight on the set of evaluation points.

`exists_uniform_of_isMeromorphicOn` uses the local numerator and scalar
denominator supplied by Fréchet meromorphy. The denominator is holomorphic
with nonzero germ, and each point evaluation of the numerator is
holomorphic by `evalCLM`. A closed parameter ball inside the
neighbourhood of holomorphy is compact, so the preceding estimate gives
one bound over its interior and each set of evaluation points on which
the weight is bounded. The numerator is continuous in the group variable
and invariant under the rational lift by membership in the uniform
growth space. On the regular set the evaluated numerator is the product
of the denominator and the evaluated meromorphic family.

These are consequences of the Fréchet uniform growth topology in
`CentralCoverAutomorphicForms` and the continuous linear tests in
`IsMeromorphicOn`. Bernstein–Lapid, *On the meromorphic continuation of
Eisenstein series*, §3.1, p. 192, use continuous linear tests for
holomorphy in locally convex spaces, and §7.1, pp. 210–211, gives the
growth-space topology used for Eisenstein series.
