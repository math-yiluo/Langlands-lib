# Comparing mass on two regions of orbital integration

Arthur, *The local behaviour of weighted orbital integrals*, §5,
pp. 245–247, uses the density for a unipotent orbit. In §6,
pp. 250–253, comparison of measures enters the analysis of the
corrected extremal vectors. For the central shift of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.5, pp. 194–195, one needs a positive measure estimate
in polynomial coordinates. `DensityMassStatement` is a derived
measure comparison for passing to those coordinates. The two lemmas
are stated here without Lean proofs.

## The reference region

Use `DensityData` and write $N$ for the radical. A `Reference` gives a
map $f$ from $Y\times X\times N$ pushing $dy\otimes\nu\otimes du$
to a measure $\rho$ and a measurable set $L$ of positive finite
$\rho$-measure. In the application $\rho$ is the marginal on the
Levi quotient times the radical in a reference parabolic. Over $L$
one requires almost surely that $x\in T$ and that $e((x,z),n)\in W$
for every auxiliary $z\in K$. For two real functions, `Matches`
requires on this same part, almost surely, that
$$ g(f(y,x,n))=h(e((x,z),n)) \qquad(z\in K). $$
There is no need to choose an inverse to $f$.

## Distribution bound

`DensityComparisonStatement` asserts for measurable matching functions
and each measurable set $E\subset\mathbb R$ that
$$
 \rho(L\cap g^{-1}(E))\le dy(Y)\,dz(W\cap h^{-1}(E)),
$$
where $dz$ denotes additive Haar measure in the coordinates of $e$.
To see this, take the joint measure $\pi$ and section set $B\subset
T\times K$ from `DensitySectionStatement`. Use $dy\otimes\pi\otimes du$.
On the left, projection to the first marginal of $\pi$ and application
of $f$ give exactly $\rho$. On the preimage of $L$, the second
projection of $\pi$ belongs almost surely to $B$ and has first
coordinate $x$. Thus the event on the left implies the event on the
right almost surely. The second marginal and the volume formula for
$e$ give the right side, including the mass of $Y$.

`DensityPositiveStatement` applies this comparison along a filter,
assuming measurable functions at each parameter and eventual matching.
`PositiveMass` on the left yields `PositiveMass` on the right. Use for
$E$ the fixed closed interval with positive lower endpoint given by
the first estimate. One can divide its mass lower bound by $1+dy(Y)$,
which is finite and strictly positive.
