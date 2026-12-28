# Induction of measured invariant orbital integrals

`MeasuredInductionLaws` gives the induction lemma of Mœglin–Waldspurger, volume 1, II.1.7, pp. 199–203, and the bound (12), with explicit analytic and chart hypotheses. Haar measures and the normalized constant terms are fixed as in `InductionInterval`.

First, `TestSplitting` at a source point implies `GeneralDescent` for every ambient test class. This passes from noninvariant descent on tests and splitting of the compact restriction maps to the invariant identity at translated points.

Next assume the finite descent estimates of `UniformEstimate` in every system, compatibility of the source parameters, `TestSplitting` and `SpecializationCharts` at every source point. These include the finite induced point expansion, the ordinary orbital descent and locality inputs, and the common root realization. Then there is a single exponent $s>0$ such that the sum $\varphi(a)$ of p. 199 tends to the inducing row at the induced point distribution with error bounded by $C r(a)^s$ along the source directions. The constant and the neighborhood may depend on the point and test.

Suppose in addition that the source distributions are the generators of a measured point family, the character has norm one and each point orbit closure contains finitely many orbits. For every geometric distribution $\delta$ on the source $M$, the distribution $c^*\delta$ induced to $L$ is geometric, and

$$I_L^G(c^*\delta)=\sum_{L'}d_M^G(L,L')\,(\mathrm{ct}_{L'}^G)^* I_M^{L'}(\delta).$$

Here $c$ is the constant term from $L$ to $M$, and $\mathrm{ct}_{L'}^G$ is the constant term from $G$ to $L'$. The equality is in the dual of the ambient test quotient. No spanning or invariant descent formula is needed as an extra premise.
