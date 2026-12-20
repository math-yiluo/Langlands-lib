# Computing the external tensor character

`Langlands.Endoscopy.Generic.externalTrace` proves `ExternalTraceStatement`
of the module `Langlands.Endoscopy.Generic.ExternalTrace`: for a
Schwartz–Bruhat test \(f\) on \(G\times H\) with a pointwise expansion
\(f(x,y)=\sum_k u_k(x)b_k(y)\), the character of the external tensor product
\(\rho\boxtimes\sigma\) for the product Haar measure \(\mu\times\nu\) is
\(\sum_k \Theta_\rho^\mu(u_k)\,\Theta_\sigma^\nu(b_k)\). This derives the
product character calculation used in the setting of AGIKMS §§1.5–1.6
(pp. 19–23), Corollary D.1.3 (pp. 180–181) and §D.3 (pp. 183–188) directly
from the definition of the integrated action.

For a pure test \(u\otimes b\) and a pure vector \(x\otimes y\),
`tensorAction` takes the two simple functions `Hecke.actionIntegrand` on the
factors. The rectangles formed from their fibers give a finite indicator
presentation of the product integrand. When a tensor value is nonzero, both
factor values are nonzero and both fibers have finite measure. Thus
`Hecke.integratedAction_eq_sum_of_presentation` applies. The rectangle
formula `Measure.prod_prod` and bilinearity identify this integral with the
tensor of the two integrated vectors. Equality on pure vectors gives the
operator identity: the integrated action of \(u\otimes b\) on
\(V\otimes W\) is the tensor product of the integrated actions of \(u\) and
\(b\).

`tensorTrace` factors the tensor of two finite-rank endomorphisms \(A,B\)
through the tensor product of their finite-dimensional ranges. The trace
identity `FiniteRankEnd.trace_eq_of_factorization` moves the trace to that
space. Functoriality of the tensor product and
`LinearMap.trace_tensorProduct'` then give the product of the traces of
\(A\) and \(B\) restricted to their ranges, which by definition are the
finite-rank traces of \(A\) and \(B\).

Finally, extensionality turns the given pointwise expansion into the
equality of tests \(f=\sum_k u_k\otimes b_k\). Linearity of the
distribution character reduces its evaluation to the pure tests, where the
two lemmas above give the product of the factor characters.
