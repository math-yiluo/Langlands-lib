# Proof of the restriction of weak meromorphic families to imaginary lines

`weakRay` proves `WeakRayStatement` of
`Langlands.Stabilization.Local.WeightedReal.WeakRay`; the statement page
explains the two assertions and their use for the ray values in
`HasRayValues`. The proof uses only the standard axioms. Throughout,
\(V\) is a complex Banach space, \(V'\) its continuous dual, and norms on
\(\mathbb C^n\) and \(\mathbb R^n\) are sup norms, so that balls in
\(\mathbb C^n\) are polydiscs. For a direction \(\xi\in\mathbb R^n\) the
private map `line ξ` is the complex linear map
\[
  \ell_\xi:\mathbb C\to\mathbb C^n,\qquad s\mapsto is\xi ,
\]
and `line_real` records that \(\ell_\xi(t)\) is `realSlice 0 (t • ξ)` for
real \(t\).

## Analyticity in norm: the vector Cauchy integral

Let \(h:\mathbb C\to V\) be such that \(\varphi\circ h\) is holomorphic on
an open set \(W\ni 0\) for every \(\varphi\in V'\).

*Norm continuity* (`weak_continuous`). Consider the operators
\(g(z):\mathbb C\to V\), \(v\mapsto v\,h(z)\). For each \(v\) and
\(\varphi\) the function \(z\mapsto\varphi(g(z)v)=v\,\varphi(h(z))\) is
holomorphic on \(W\), so `WeakHolomorphy.continuousAt_of_weak`, which
rests on the uniform boundedness principle and the Schwarz lemma and here
needs only completeness of the source space \(\mathbb C\), shows that
\(g\) is continuous in operator norm at every point of \(W\). Evaluating at \(1\) gives continuity of \(h\) on \(W\) in
the norm of \(V\).

*Cauchy transform* (`weak_analytic`). Choose \(r>0\) with
\(B(0,r)\subseteq W\) and put \(R=r/2\), so the closed disc
\(\overline B(0,R)\) lies in \(W\). Since \(h\) is norm continuous on the
circle \(|z|=R\), the Bochner integral
\[
  C(w)=\frac1{2\pi i}\oint_{|z|=R}\frac{h(z)}{z-w}\,dz
\]
exists, and Mathlib's `hasFPowerSeriesOn_cauchy_integral` shows that
\(C\) is given by a convergent power series on \(|w|<R\). Completeness
of \(V\) is used here.

*Identification with \(h\).* Fix \(|w|<R\) and \(\varphi\in V'\). A
continuous linear map commutes with the circle integral (`map_circle`,
from `ContinuousLinearMap.intervalIntegral_comp_comm`), so
\[
  \varphi(C(w))=\frac1{2\pi i}\oint_{|z|=R}\frac{\varphi(h(z))}{z-w}\,dz
  =\varphi(h(w)),
\]
the second equality being the scalar Cauchy formula
`DifferentiableOn.circleIntegral_sub_inv_smul` for the function
\(\varphi\circ h\), holomorphic on the closed disc. Continuous linear
functionals separate the points of \(V\) by the Hahn–Banach theorem
(`SeparatingDual.eq_iff_forall_dual_eq`), hence \(C=h\) on the open disc
and \(h\) is analytic at \(0\). This is the first assertion.

## The local data and the good directions

For the second assertion let \(F\) be meromorphic on \(U\). The local
presentation of `IsMeromorphicOn` at \(0\) gives an open connected
\(O\ni 0\), a holomorphic scalar \(g\) on \(O\), not identically zero
there, and a weakly holomorphic \(h:\mathbb C^n\to V\) on \(O\) with
\(g(s)F(s)=h(s)\) for \(s\in U\cap O\). `HasLocalDivisor U` gives an open
preconnected \(W\ni 0\) and a holomorphic \(b\) on \(W\), not
identically zero there, with \(z\in U\) whenever \(z\in W\) and
\(b(z)\neq 0\). Choose \(r>0\) with \(B(0,r)\subseteq W\cap O\) and put
\(p=bg\), holomorphic on \(B(0,r)\). By the identity theorem on the
connected sets \(W\) and \(O\), `exists_mul_ne_zero_of_isOpen_subset`
gives a point of \(B(0,r)\) at which \(p\neq 0\).

The set of good directions is the private set `directions p r`,
\[
  A=\{\xi\in\mathbb R^n:\ \exists t\in\mathbb R,\ it\xi\in B(0,r)
     \text{ and } p(it\xi)\neq 0\}.
\]

*Openness* (`open_directions`). If \(t\) is a witness for \(\xi\), the
map \(\eta\mapsto it\eta\) is continuous and \(p\) is continuous at
\(it\xi\), an interior point of the ball. So for \(\eta\) near \(\xi\)
the point \(it\eta\) lies in the ball and \(p(it\eta)\neq 0\): the same
\(t\) is a witness for \(\eta\).

*Density* (`dense_directions`). Let \(\xi\in\mathbb R^n\) and let \(B\)
be an open neighbourhood of \(\xi\); suppose \(B\cap A=\emptyset\).
Choose a real \(t\neq 0\) with \(z=it\xi\in B(0,r)\), which is possible
because \(t\mapsto it\xi\) is continuous with value \(0\) at \(t=0\).
Choose \(\delta>0\) such that \(\xi+t^{-1}y\in B\) and
\(z+iy\in B(0,r)\) for every real \(y\) with \(\|y\|<\delta\). Since
\[
  it\,(\xi+t^{-1}y)=z+iy,
\]
the number \(t\) would be a witness for \(\xi+t^{-1}y\in B\) unless
\(p(z+iy)=0\). Hence \(p\) vanishes on the totally real slice
\(\{z+iy:\|y\|<\delta\}\). The identity theorem on a totally real slice,
`eqOn_zero_of_realSlice`, gives \(p=0\) on a polydisc about \(z\)
contained in \(B(0,r)\), and the identity theorem on the convex set
\(B(0,r)\), `eqOn_zero_of_convex_of_eventuallyEq_zero`, gives \(p=0\) on
all of \(B(0,r)\). This contradicts the choice of a point where
\(p\neq 0\), so \(A\) is dense.

## Meromorphic restriction

Fix \(\xi\in A\).

*The line avoids the divisor* (`nonzero_line`). The function
\(s\mapsto p(is\xi)\) is holomorphic on the convex open set
\(D=\ell_\xi^{-1}(B(0,r))\ni 0\) of \(\mathbb C\). By the dichotomy of
isolated zeros (`AnalyticAt.eventually_eq_zero_or_eventually_ne_zero`)
it either vanishes near \(0\) or is nonzero on a punctured neighbourhood
of \(0\). In the first case it would vanish on \(D\) by
`eqOn_zero_of_convex_of_eventuallyEq_zero`, in particular at the real
witness \(t\) of \(\xi\), which lies in \(D\); this is impossible. So for
complex \(s\neq 0\) near \(0\) we have \(is\xi\in B(0,r)\) and
\(b(is\xi)g(is\xi)\neq 0\). Then \(b(is\xi)\neq 0\) gives
\(is\xi\in U\), and also \(is\xi\in O\) and \(g(is\xi)\neq 0\).

*The complex germ.* The composite \(h\circ\ell_\xi\) is weakly holomorphic
on the open set \(\ell_\xi^{-1}(O)\ni 0\), since composition with the
complex linear map \(\ell_\xi\) preserves holomorphy of each
\(\varphi\circ h\). By the first assertion it is analytic in norm at
\(0\). The scalar \(g\circ\ell_\xi\) is holomorphic, hence analytic, at
\(0\). Therefore \((g\circ\ell_\xi)^{-1}\cdot(h\circ\ell_\xi)\) is
meromorphic at \(0\) (Mathlib's `MeromorphicAt.inv` and
`MeromorphicAt.smul`). On the punctured neighbourhood above,
\(is\xi\in U\cap O\) and \(g(is\xi)\neq 0\), so this quotient equals
\(F(is\xi)\); by `MeromorphicAt.congr`, \(F\circ\ell_\xi\) is
meromorphic at \(0\) as a function of the complex variable.

*Restriction to real \(t\).* The inclusion \(\mathbb R\to\mathbb C\) maps
punctured neighbourhoods of \(0\) into punctured neighbourhoods of
\(0\). Pulling back the eventual statement \(is\xi\in U\) gives
\(it\xi\in U\), that is `realSlice 0 (t • ξ) ∈ U`, for all sufficiently
small real \(t\neq 0\). Finally \(t\mapsto F(it\xi)\) is the composite of
the complex meromorphic germ \(F\circ\ell_\xi\) with the real analytic
inclusion `ofRealCLM`, so it is meromorphic at \(0\) in the real sense by
Mathlib's `MeromorphicAt.comp_analyticAt`. Both conclusions hold for
every \(\xi\) in the open dense set \(A\), which proves the second
assertion.
