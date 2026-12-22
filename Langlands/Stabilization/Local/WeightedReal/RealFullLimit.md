# The two perturbation formulas for the full real Levi

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
V.1.3, p. 474, uses the modification of the weighted orbital integral in
II.1.5(1), p. 194. `RealFullLimitStatement` compares it with Arthur's formula
in II.1.2(2), p. 186, and the equisingular formula of II.1.2, pp. 185–186,
in the case \(\tilde M=\tilde G\).

Use `fullLeviChart D`, the full Levi with identity inclusion and the same
origin, and `RealJData` with \(\mathfrak a_M=\mathfrak a_G\) (`centralSpace R`).
Every real point \(p\), including a singular one, is equisingular in this
chart. Fix a character \(w\), Haar measures on the ambient group and the
neutral centralizer, and a compact smooth test function. Write \(J_0\) for
`equisingularJ` with the initial heights, Euclidean volume and the quotient
measure for this pair of Haar measures. The statement asserts
\[
  \mathrm{mwSum}=\mathrm{arthurSum},\qquad
  \mathrm{mwSum}(0)=J_0,\qquad
  \mathrm{weightedJ}=\mathrm{arthurJ}.
\]
The first equality is one of functions of the perturbing height. The third
uses the same `limUnder` operation on both functions. If either sum tends to
\(z\) along `regularApproach`, then \(z=J_0\) and both limit expressions
equal \(J_0\).

The specialization follows from the absence of nonzero restricted roots.
There is just one Levi term. Its spectral coefficient is the empty chamber
product with denominator one, and its value at height zero uses the
unperturbed point. Zero itself is an allowed height in the approach filter.
The statement makes no assertion of integrability or existence of the limit.
