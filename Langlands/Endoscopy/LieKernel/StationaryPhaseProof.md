# Stationary phase for the Lie algebra Fourier kernel

`Langlands.Endoscopy.LieKernel.stationaryPhase` proves [the fixed-pair stationary phase formula](StationaryPhase.md). Its source is J.-L. Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), VIII.1, p. 79, with the stationary phase argument in VIII.2–4. We give the proof directly in the self-dual Cartan normalization of the kernel. The proof allows arbitrary coherent choices of centralizer measures.

Fix regular $x,y$ and write $B$ for the invariant pairing, $\psi$ for the additive character, $\delta$ for the square root of the absolute Lie discriminant, and $\mathfrak t$ for the Cartan of $y$. Let $S$ consist of the distinct rational conjugates of $x$ lying in $\mathfrak t$. For every $z\in S$, put
$$
q_z(\bar h,\bar k)=B([h,z],[y,k]),\qquad
E_z(a)=\gamma\big(v\mapsto\psi(aq_z(v,v)/2)\big)\,\psi(aB(z,y)),
$$
where the bars denote classes modulo $\mathfrak t$ and $\gamma$ is `Theta.weilIndex`. The conclusion for all sufficiently large $|a|_F$ is
$$
\widehat i_P(ax,y)=\widehat i_P(x,ay)=\sum_{z\in S} E_z(a).
$$

## From the kernel to an orbital integral

[StationaryAlgebra](StationaryAlgebra.md) proves finiteness by the finite coset cover of the torus normalizer, and constructs the symmetric nondegenerate forms by descent to the quotient. A regular $z\in S$ has the same torus and Cartan as $y$.

Write $A$ and $b(y)$ for the ambient and toral scales in a normalization of $P$. Testing the kernel identity on small lattice cosets in [StationaryTests](StationaryTests.md) reduces the two kernel values to a common integral $I$ multiplied respectively by
$$
\frac{b(y)}A\delta(ax)\delta(y),\qquad
\frac{b(y)}A\delta(x)\delta(ay).
$$
In this integral $v=g^{-1}\cdot x$ on $T_x\backslash G(F)$, and the integrand is $\psi(aB(v,y))$ with a compact cutoff in $v$. The sign comes from the positive Fourier transform of the coset test. [StationaryCutoff](StationaryCutoff.md) uses double annihilation to allow an arbitrarily large radial cutoff for each $a$.

## Evaluation at high frequency

[StationaryNoncritical](StationaryNoncritical.md) applies cancellation by right translations on balls where $|a|_F\|[y,v]\|^2$ dominates $\|v\|$. The uniform separation estimate of [StationaryGeometry](StationaryGeometry.md) puts the points of small normalized gradient inside prescribed neighborhoods of the finitely many critical points, even on the noncompact orbit. [StationarySum](StationarySum.md) combines these arguments with disjoint neighborhoods. It fixes a sufficiently large constant $C$ and uses a radius $r$ with $|a|_F r^2=C$. The remaining integral is over $\|[y,v]\|\le r$ in those neighborhoods.

Near $z$, [StationaryOrbit](StationaryOrbit.md) transports the quotient chart from $y$ using equality of tori and rational conjugacy. Coherence gives the chart density $A/b(y)$ against the self-dual measure on $\operatorname{im}(\operatorname{ad}y)$. This accounts for the conversion between exponential and self-dual measures in Waldspurger 1995, I.6–7, pp. 45–46. The reciprocal density already appears in the kernel factors above.

[StationaryCritical](StationaryCritical.md) identifies the gradient region in this chart with a compact open additive subgroup cut out by the derivative of the gradient. The phase has quadratic term $q_z/2$ and a remainder of order at most $r^3$. Since $|a|_F r^3=Cr$ tends to zero, the character is trivial on the scaled remainder. The subgroup contains a ball of radius a fixed positive multiple of $r$, so [StationaryGauss](StationaryGauss.md) applies for sufficiently large $C$. It gives the inverse discriminant factors and the Weil index. Thus the contribution to $I$ is
$$
\frac{A}{b(y)}\frac{E_z(a)}{\delta(z)\delta(ay)}.
$$

## Normalization and the empty case

For each $z\in S$, rational conjugacy gives $\delta(z)=\delta(x)$ and $\delta(az)=\delta(ax)$. The scalar dilation law for $\delta$ has the same exponent at $z$ and $y$ because their Cartans agree. Hence $\delta(ax)\delta(y)=\delta(z)\delta(ay)$. `normalize_term` cancels the factors for both dilations separately at each summand. This needs no choice of a point in $S$. If the orbit misses the Cartan, both sums are empty and `stationaryPhase_vanishes` gives simultaneous eventual vanishing.
