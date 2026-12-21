# Rational classes in a contracting Levi chamber

`PrincipalCuts.Descent.ChamberStatement` gives a criterion for comparing a
pair of measured rational orbits on a translated Levi coset. It concerns a
single parabolic chart, with arbitrary automorphisms on the ambient group and
Levi group. The chart identifies the twisted Levi space with the image of its
group embedding $i$.

## Jacobian of the commutator

`Contracts m` means that the automorphism $A$ induced by $m$ on the radical
preserves some compact open subgroup $V$ in the forward direction, and for
every $u$ there is a nonnegative $n$ with $A^n u$ in $V$. The first assertion
is that, whenever the commutator Jacobian $a$ of the chart exists at $m$,
$$
    r(m)^2 a=1,
$$
where $r$ is the chart's positive square root of the modulus.

The reason for this normalization is that applying $A$ to the commutator
$A^{-1}(u^{-1})u$ gives $u^{-1}A(u)$. Its preimage of $V$ is exactly $V$.
Indeed, if $u^{-1}A(u)$ belongs to $V$, so do all its forward iterates, and
membership of $A^n u$ then gives membership of $u$ by descending induction.
The two image-measure formulas on $V$ therefore yield the asserted identity
by cancellation of its finite positive volume.

## Comparison on a coset

A `Chamber` is a subset $C$ of the Levi consisting of contracting elements
such that ambient twisted conjugacy of images of two of its points implies
Levi twisted conjugacy. Let $L=Vh$ for an open subgroup $V$ of the Levi.
Suppose $z$ is central, $zL$ lies in $C$, and $r$ is constant on $zL$.
Consider measured ambient orbits $x,x'$ related by `Orbit.Corresponds` for
the identity, and Levi orbits $y,y'$ related by `Orbit.Shift` by $z$. Assume
that $y'$ has representative in $C$ and extends to $x'$ by `Descent.Extends`.

For every $m$ in $L$, the ambient representative of $x$ is twisted conjugate
to $i(zm)$ exactly when the Levi representative of $y$ is twisted conjugate
to $m$. If $y$ meets $L$, `Descent.Corresponds` holds for $z,h,x,y$. In
particular the full centralizer isomorphism carries the Levi Haar measure to
the ambient one, and the discriminant multipliers satisfy
$d(x)r(zh)=d(y)$. The factor comes from the extension formula
$d(x')=d(y')r(y')a$, the first assertion, and the constancy of $r$ along the
conjugacy class supplied by the chart's Jacobian condition.

This internal criterion isolates the normalization and rational conjugacy
steps in the central translation argument of Xu, *On the cuspidal support of
discrete series for p-adic quasisplit $Sp(N)$ and $SO(N)$*, Appendix C
(arXiv 1504.08364, especially the discriminant comparison), relevant to the
principal transfer in Xu, *On Mœglin's parametrization of Arthur packets for
$p$-adic quasisplit $Sp(N)$ and $SO(N)$*, Appendix A, pp. 946–950. It leaves
existence of a chamber and of the chart's Jacobian as geometric hypotheses.
