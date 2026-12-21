# Raw orbital integrals for local transfer

`Langlands.Endoscopy.Transfer.OrbitalStatement` compares two centralizer conventions, gives convergence statements and specifies the covariance of the stable integral. All the integrals here omit discriminants. The definitions use `Langlands.Endoscopy.SimultaneousTransfer.Centralizer`, `Source` and `Stable`. In particular the quotient, Haar measures and test functions used for a single datum are the same objects used to form simultaneous transfer rows.

## Full stabilizer

For a second countable topological group $A$ with the Borel measurable structure, a group automorphism $\theta$, and $p\in A$, let $I_p$ be the group of $x$ fixing $p$ under $p\mapsto x^{-1}p\theta(x)$. An `OrbitMeasure` for $I_p$ specifies closedness, a right invariant Haar measure on $I_p$ and a measure on the left quotient compatible with this measure and the given ambient measure by the Weil formula. For a multiplicative character $\omega:A\to\mathbb C^\times$ trivial on $I_p$, `twistedOrbitalIntegral` is

$$
 O_p^{\theta,\omega}(f)=\int_{I_p\backslash A}\omega(x) f(x^{-1}p\theta(x))\,d\dot x.
$$

If the character fails this condition, `weightedOrbit` sets the integrand to zero. This convention allows an integral to be written at every point. `orbitalIntegral` sets $\theta=1$ and $\omega=1$. For Haar ambient measure and trivial character the first clause identifies these definitions with `Langlands.TraceFormula.twistedOrbitalIntegral` and `Langlands.TraceFormula.orbitalIntegral` using exactly the same quotient measure. This comparison concerns even arbitrary functions in Lean's total integral convention. Absolute convergence needs additional hypotheses.

## Local source and components

The two local clauses are over a nonarchimedean local field of characteristic zero. The group schemes have the affineness and local finite type hypotheses in the statement. For a connected reductive source in a rational chart, `Source` includes the finite geometric outer order hypothesis, a continuous character, an ambient Haar measure and centralizer data. A `Regular` point is twisted semisimple with a smooth affine commutative centralizer whose identity component is a torus. Write $I=I_p(F)$ and $U=I_p^\circ(F)$ for the full and neutral rational groups. The neutral group means rational points of the geometric identity component. `sourceOrbital` uses $I$ and a Schwartz–Bruhat test.

`Source.components` gives counting measure on $U\backslash I$ in the intermediate Weil formula. Thus $d_p=\#(U\backslash I)$ is the index on rational points. For each such $p$ the statement asserts absolute convergence on both quotients and

$$
 d_p^{-1}\int_{U\backslash G(F)}\omega(x) f(x^{-1}p\theta(x))\,d\dot x
     = O_p^{\theta,\omega}(f).
$$

Here the same zero convention applies separately to each quotient. The statement includes vanishing of the neutral integral when $\omega|_I\ne 1$, even if the integrand descends to $U\backslash G(F)$.

## Stable integral

In `Auxiliary` the extension $J=H_1\to H$ has induced central torus $C$ and compatible geometrically inner twists. `Stable` supplies the action by lifts, projection models, a continuous character $\chi$ on $C(F)$, Haar and quotient measures, and finite transversals. The test space consists of locally constant $k$ on $J(F)$ with $k(cp)=\chi(c)^{-1}k(p)$ and nonzero locus projecting into a compact subset of $H(F)$. Write $\bar p$ for the projection. In `auxiliaryOrbital` one integrates $k(\tilde x^{-1}p\varphi(\tilde x))$ for a lift $\tilde x$ of $x$, over $I_{\bar p}^\circ(F)\backslash H(F)$. The action and projection conditions give the descent to this quotient. The statement gives absolute convergence for every such integral. Only a semisimple projection model with the specified fixing property is required here.

`stableOrbitalIntegral` sums these integrals once per rational conjugacy class in the geometric twisted class of $p$ upstairs. `Stable.Coherent` requires transport of the subgroup measures under rational conjugation and central translation. Under this hypothesis the statement gives, for arbitrary transversals and $q$ geometrically conjugate to $cp$,

$$
 SO_q(k)=\chi(c)^{-1}SO_p(k).
$$

Taking $c=1$ gives independence of the transversal and of the point in the geometric class. The indexing follows the same principle as `Langlands.Endoscopy.StableOrbit.Orbital`, where rational classes are indexed via transporters and a left action is evaluated at the inverse of the integrating element. Here the representatives are actual regular points, and the measures are on quotients downstairs. No identification of two arbitrary families of quotient measures is asserted.

## Origin and scope

Kottwitz–Shelstad, *Foundations of twisted endoscopy* (1999), §3.3, pp. 28–29 and §5.5, pp. 70–71, especially (5.5.1), use the full twisted stabilizer on the source and the downstairs torus with lifts on the auxiliary side. The latter description applies here when the projected stabilizer is that torus. Triviality of the character on a matching stabilizer is separate from the total zero convention. Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, I.2.4, pp. 34–35, use the neutral centralizer, a rational index and discriminant normalization. The component identity above isolates the index before multiplication by the square root of the absolute discriminant. It presupposes the stated compatibility of subgroup measures. Transport across an endoscopic norm and the normalization of transfer factors are separate from these single-group comparisons. The conjunction in `OrbitalStatement` is a derived formulation of the comparisons and analytic requirements, with no assertion here of transfer existence.
