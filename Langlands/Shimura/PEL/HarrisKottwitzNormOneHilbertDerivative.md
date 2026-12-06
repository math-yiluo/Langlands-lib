# The norm derivative of the extended Harris Hilbert action

Assume \(3\le n\) or that there is a real place other than
`C.distinguished`. In this range the real multiplier \(\nu\) is positive,
so the Library's slice \(\nu^2=1\) is the group \(\nu=1\) used by Kottwitz.
The signature unitary product gives its matrix chart. See Section 1 of
Kottwitz's *On the λ-adic representations associated to some simple Shimura
varieties* (1992), printed pp. 654–655 (PDF pp. 2–3).
`harrisNormOneGroupChart_pointsExp` identifies the norm-one exponential with
the exponential curve in that product. Applying the real algebra equivalence
to the exponential and evaluating the result in each matrix factor proves
the identity.

`HarrisNormOneHilbertDerivativeStatement` uses an action of the norm-one
group by bounded operators on a complex normed space, an action of the
complexified unitary Lie algebra on a submodule, and a character of the
centre of the similitude group. Suppose the norm-one orbit derivatives in
the matrix chart at \(t=0\) agree with the Lie action for every real unitary
Lie direction and submodule vector, and that the split scalar character
along \(e^t\) has derivative \(s\) at \(t=0\). For every real similitude Lie
direction and submodule vector, the derivative of the extended orbit at
\(t=0\) agrees in the ambient norm with `extendNormOneLieAction`.

The proof applies the chart identity to the projected multiplier-zero
direction and uses `harrisNormOneExponentialDerivative`. For a real direction
\(X\) with infinitesimal multiplier \(\nu(X)\), the derivative is the
norm-one Lie action on the projected direction plus
\(\frac{\nu(X)}{2}s\) times the vector. The complex Lie chart identifies
these two terms with the extended Lie action on \(1\otimes X\).
