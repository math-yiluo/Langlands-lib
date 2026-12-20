# Exactness and generic vanishing for perverse sheaves

`genericRank_eq` proves `GenericRankStatement` for a reduced irreducible
scheme $X$ of dimension $d$ and finite type over a finite field or its
algebraic closure, with $\ell$ invertible on $X$. The dimension of the
geometric generic fibre of $H^{-d}$ gives a numerical induction parameter
for the finite length argument of Beilinson, Bernstein and Deligne,
*Faisceaux pervers* (1982), 4.3.1 and 4.3.4, pp. 112–113.

The pullback of a constructible module to a geometric point is finitely
presented. By `finiteFreeOfSubsingleton` it is a finite direct sum of regular
modules there. Evaluation takes this sum to a finite product of vector
spaces. Each factor is isomorphic to $\overline{\mathbf Q}_\ell$ by
`fieldRegularCoordinates`. Applying this to each ordinary cohomology
module gives `finiteDimensional_stalk` at every point.

For a middle perverse sheaf the ordinary lower bound gives vanishing below
$-d$, and the support inequality at the generic point gives vanishing above
$-d$ since its closure has dimension $d$. By `heart_shortExact_iff`, a short
exact sequence comes from a distinguished triangle. Evaluate the long exact
sequence of ordinary cohomology at the geometric generic point, using
exactness of `fiber`. For $0\to A\to B\to C\to0$, the terms on either side
of the three fibres in degree $-d$ are the fibres of $H^{-d-1}(C)$ and
$H^{-d+1}(A)$. Both vanish. This proves short exactness in degree $-d$,
so the finite dimensions add.

Finite dimensionality makes rank zero equivalent to the vanishing of the
fibre in degree $-d$. All the other degrees already vanish there. Use
`genericLissity` to restrict to a nonempty irreducible open of lisse
cohomology. Each locally free cohomology module on this open vanishes
by `isZero_of_generic_fiber`, so the complex vanishes there. Conversely,
every nonempty open contains the generic point, where restriction preserves
vanishing of stalks.
