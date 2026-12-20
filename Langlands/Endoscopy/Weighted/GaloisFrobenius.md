# Arithmetic degrees and the integral Lang equation

Let $K$ be a nonarchimedean local field, $\Omega$ a separable closure,
and $\phi$ any lift of arithmetic Frobenius. This construction supplies the
local Galois action for the [periodic subgroup](PeriodicFrobenius.md) in
the integral vanishing argument of Waldspurger, *À propos du lemme
fondamental pondéré tordu*, §5.4, p. 155.

The [local residue degree](../../Weil/Local/Assembly.md) uses geometric
Frobenius. Thus $\phi$ has degree $-1$ by the finite field comparison.
For $m>0$, `arithmeticMod` projects the profinite integers to the quotient
by the kernel of reduction modulo $m$, evaluates the reduction and takes
its negative. This projection is locally constant since the quotient
is finite discrete. It gives $n$ modulo $m$ on the degree of $\phi^n$.

The powers with integer exponents of the image of $-1$ are dense in the
profinite completion. Compactness allows restriction to nonnegative
exponents. Pulling back along the open residue degree map gives density
of $\phi^n i$ with $n\ge 0$ and $i$ in absolute inertia. This proves all
the properties needed for `FrobeniusDegrees.galois`.

For a group scheme $G$ over the integers of $K$, `galoisIntegral` uses
this construction on the subgroup of completed unramified integral points
fixed by some positive power of arithmetic Frobenius. If $G$ is smooth
and affine with connected special fibre, `galois_boundary` applies
[`IntegralFrobenius.boundary_integral`](UnramifiedCocycle.md) to a locally
constant cocycle $z$ with values in that subgroup and trivial on inertia.
It gives a point $a$ in the same subgroup with $z(\sigma)=a^{-1}\sigma(a)$
for every $\sigma$.
