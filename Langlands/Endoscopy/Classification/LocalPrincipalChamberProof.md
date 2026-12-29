# Commutator normalization and orbit comparison in a contracting chamber

The theorem `PrincipalCuts.Descent.chamber` proves
[`ChamberStatement`](LocalPrincipalChamber.md). It is an internal consequence
of the [parabolic chart](../SimultaneousTransfer/ParabolicIntegral.md),
the measured orbits and the chamber hypotheses. It assumes a Jacobian in
the normalization calculation. The orbit comparison obtains one from
[`Descent.Extends`](LocalPrincipalDescent.md). Neither calculation requires
constructing a chamber.

## The volume calculation

Write $A=\mathrm{adU}(m)$ and let $V$ be the compact open subgroup of
the radical given by `Contracts`. For the chart commutator $c$, we have
$$
    c(u)=A^{-1}(u^{-1})u,\qquad A(c(u))=u^{-1}A(u).
$$
The preimage of $V$ under $A\circ c$ is $V$. Forward stability gives
$u^{-1}A(u)\in V$ for $u\in V$. Conversely, suppose $u^{-1}A(u)\in V$
and choose $n$ with $A^n(u)\in V$. Induct on $n$, allowing $u$ to vary.
For $n=0$ the conclusion is immediate. In the successor case apply the
induction hypothesis to $A(u)$, using
$A(u)^{-1}A^2(u)=A(u^{-1}A(u))\in V$. Then
$u=A(u)(u^{-1}A(u))^{-1}\in V$.

`Contracts.root_sq_mul` applies `Jacobian` at the identity conjugator
and then `modulus`. Writing $r$ for the root at $m$ and $\mu$ for the
radical Haar measure gives
$$
   a^{-1}(r^2)^{-1}\mu(V)=(A\circ c)_*\mu(V)=\mu(V).
$$
The commutator and $A$ are continuous, so their pushforwards compose.
Openness and the presence of the identity give positive volume, and
compactness gives finite volume. Lean applies `ENNReal.toNNReal` to the
mass equality, cancels this nonzero volume and inverts to get $r^2a=1$.

## Conjugacy on the coset

Use $p^t=t^{-1}p\theta(t)$ in the ambient group and the same notation
with $\tau$ in the Levi. Write $x,x',y,y'$ also for the chosen points.
The ambient correspondence supplies $t$ such that
$x^t=x'=i(y')=i(zy)$. Here the last two equalities use the extension,
`Descent.inclusion` and the [central shift](LocalPrincipalShifts.md).
For $m\in Vh$ the two Levi points $zy$ and $zm$ lie in the chamber.
If $x^s=i(zm)$, then $t^{-1}s$ carries $i(zy)$ to $i(zm)$.
Chamber separation gives $(zy)^u=zm$ in the Levi. Since $(zy)^u=zy^u$
by centrality, cancellation gives $y^u=m$. Conversely, $y^u=m$ gives
$x^{t i(u)}=i(zm)$ by the left and right equivariance of the chart.

## Measures and discriminants

The conjugator $t$ also determines the direction of transport. In
[`SameOrbit`](SwapOrbital.md), the identity coordinate change followed
by conjugation sends $b\in Z_\theta(x)$ to $t^{-1}bt\in Z_\theta(x')$.
`Calibrated.map_eq` turns the single volume comparison into equality of
Haar measures under pushforward. The centralizer is closed and inherits
second countability from the ambient group. Inverting the isomorphism
therefore gives a measure-preserving map back to $Z_\theta(x)$.

In the Levi, $(zy)^u=zy^u$ identifies $Z_\tau(y)$ and $Z_\tau(y')$ as
equal subgroups. After eliminating this equality, `Orbit.Shift` gives
ordinary equality of the orbit measures from their heterogeneous equality.
Compose the resulting identification with the extension isomorphism and
the inverse ambient isomorphism. The composite sends $b$ to $t i(b)t^{-1}$,
so it satisfies $e(b)t=t i(b)$ and preserves the subgroup measures.

Finally, a hit $y^u\in Vh$ gives
$r(y')=r((y')^u)=r(zy^u)=r(zh)$ by `Jacobian` and the coset hypothesis.
The extension gives $D_{x'}=D_{y'}r(y')a$ after using injectivity of the
real embedding into $\mathbb C$. Apply the volume calculation at $y'$,
which contracts because it lies in the chamber. Since the two changes of
representative preserve the corresponding discriminants,
$$
     D_x r(zh)=D_{y'}r(y')^2 a=D_y.
$$
Together these identities give `Descent.Corresponds` for every hit.
