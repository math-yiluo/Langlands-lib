# The strict induction bound for a descended pair

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.5.9, p. 830, uses the strict inequality
\(N(\bar H_{\rm SC},G'_{\epsilon,\rm SC},j_*) < \dim G_{\rm SC}\)
to apply VI.5.6. The exceptional locus is defined in VII.3.3, p. 790.
The dimension reduction and equality argument used here are in vol. 1,
III.6.1, pp. 376–379, and the lemma at the end of III.6.2, p. 382.

`DescentStrictStatement` takes the numerical result `DescentRankStatement`
and the scale computation `NonstandardBoundStatement` as premises. Its
first assertion concerns a component of the second pinned group of a
nonstandard pair. Write \(U\) for the Galois stabilizer `fixer` of the
component containing the vertex \(i\). This subgroup uses the action on
the actual root indices, with the **set** of vertices stabilized.

For this component `Reduction` gives the finite Galois set \(\Omega\) of
twist cycles after passage to the adjoint centralizer in III.6.1. Its
positive invariant weights are the dimensions of the cycles. At a
distinguished cycle \(a\) the weight is \(c\dim H\) for a supplied period
\(c>0\) and a simple shape \(H\). The containment \(U\subset V_a\), with
\(V_a\) the stabilizer of \(a\), is the field containment on p. 378.
The number \(d\) of copies is defined to be \([V_a:U]\).

Assume `Fits k H d` and that the sum of the weights is at most \(n\).
Then the component degree times the cost of \(k\) is at most \(n\).
Equality holds **if and only if** the sum is \(n\), the orbit of \(a\)
is all of \(\Omega\), \(c=1\), \(U=V_a\), and `Full k H` holds. These
five conditions form `Saturated`.

The second assertion uses `Geometry P p T` for a stable pair \(p\)
and nonstandard triple \(T\). Each vertex has a scale profile. For a
positive cost we require a reduction as above, with \(n=\dim G_{\rm SC}\).
For saturated configurations the geometric inputs are the following.

* `Folding` gives trivial character class, a pinned simply connected
  group over a finite extension, an identification by restriction of
  scalars after an inner change of origin, and the Cartan matrix and
  diagram order for the host shape.
* `Marked` gives a torus representative \(z(t/\theta(t))\) of the
  parameter of \(p\), with \(z\) central.

We also require `FullCentre` for particular triplets. The conclusion is
\(N(T)\leq\dim G_{\rm SC}\), with strict inequality if the dimension is
positive and the class of \(p\) lies outside `P.exceptional`. At dimension
zero the weak bound forces \(N(T)=0\). The statement includes no
construction of the subsystem reductions, pinned models or marked points
from an arbitrary global datum. These are the geometric inputs needed
to use the equality analysis in the global setting.
