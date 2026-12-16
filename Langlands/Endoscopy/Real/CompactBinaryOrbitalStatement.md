# The compact binary quotient and transfer to a point

This calculation concerns the anisotropic binary case of the real outer character problem in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Appendix E.1, pp. 195–197 (`agikms-2410-13504-v3-pdf`). The coset version of the matching equation is Kaletha, (7.2.1), §7.2 (`kaletha-disconnected-2210-02519-v2`). The measure convention is motivated by the exact sequences for $1-\theta$ before Lemma 6.5.3 and the matching equation in the proof of Lemma 6.6.1 in Kaletha–Mezo, pp. 48–52 (`kaletha-mezo-2605-06922-v1-pdf`).

## One orbit

Let $G$ be the special orthogonal group of $2(x^2-dy^2)$ for $d<0$, and let $e:S^1\to G$ be a rotation chart with $r^2=-d$. The reflection $\theta$ acts by inversion. All elements on the twisted coset form one orbit by `CompactBinary.IsRotation.transitive`. For $t\in G$ put $Z_t=\{x:x^{-1}t\theta(x)=t\}$. With Haar measure $\mu$ on the circle, a two-sided Haar measure $\eta$ on $Z_t$ and a compatible quotient measure $\nu$ for $e_*\mu$ and $\eta$, write
$$
O_t(f)=\int_{Z_t\backslash G} f(x^{-1}t\theta(x))\,d\nu(x).
$$
This is `TraceFormula.twistedOrbitalIntegral` with the actual left coset space. `QuotientIntegration.IsCompatible` includes right invariance and the Weil integral formula. All measurable structures in the comparison are Borel.

The one-summand equation `PointTransfer` asks for a function $F$ on the one-point space with $F(*)=cO_t(f)$. The scalar $c$ is left variable to test the normalization. The comparison concerns this equation and the explicitly specified packet. Identifying its coefficient independently with a normalized absolute transfer factor from the endoscopic datum is a separate problem.

## Statement

`CompactBinaryOrbitalStatement` asks for a rotation chart with $r=\sqrt{-d}$ for every negative discriminant and choice of its complex square root. For every stable orthogonal section with that discriminant it asserts `HasPointComparison`.

* The full parameter centralizer contains an element of determinant $-1$.
* For every $t$ and $\mu$ there exists a probability Haar measure on $Z_t$ giving each point mass $1/2$ and admitting a compatible quotient measure.
* For any $\eta,\nu$ as above, any full parameter centralizer element of determinant $-1$ and any complex $c$, `PointIdentity` holds exactly when $c=\eta(Z_t)$. It requires both the refined and arbitrary extension sums of `CompactBinaryPacketStatement` to take the value $F(*)$ for every continuous $f:G\to\mathbb C$ and every $F$ satisfying `PointTransfer`. In particular the scalar is one for probability Haar measure on $Z_t$. In this case the orbit function is integrable and each such $f$ has a unique transfer for $c=1$.

## Geometric results proved here

`IsRotation.twistedConj_eq` changes the parameter $z$ of the circle integral to $z^{-1}$ to obtain the left quotient convention. The stabilizer condition is $z^2=1$. Passing to complex numbers gives precisely $1,-1$. The chart transports compactness, Hausdorffness and second countability to $G$. The stabilizer is finite and closed. Its Haar measure normalized on the entire compact subgroup is a probability measure. Commutativity gives right invariance on both groups, so `compatibleMeasureExists` gives a quotient measure. Translation equates the two singleton masses and their disjoint union has mass one. `IsRotation.angle` lifts $1-\theta$ to $x\mapsto x-(-x)$ in angle coordinates. Its derivative at zero is two, so the singleton mass times the absolute derivative is one, as shown in `IsRotation.mass_formula`.

For the continuous function $x\mapsto f(x^{-1}t\theta(x))$ on the compact group, `average_orbit` gives the constant value on each coset times $\eta(Z_t)$. Applying the Weil integral formula, changing variables along $e$, and using invariance of circle Haar measure under inversion gives `IsRotation.quotient_scaled`,
$$
\eta(Z_t) O_t(f)=\int_{S^1} f\big(e(z)t\theta(e(z))^{-1}\big)\,d\mu(z).
$$
It also gives integrability of the scaled orbit function. `IsRotation.quotient_integral` specializes both conclusions to probability Haar measure on the stabilizer. Finally `IsRotation.factor_iff` proves necessity of the coefficient on the geometric side by taking $f=1$. The integral on the right is the nonzero total mass of $\mu$, so the orbital integral can be cancelled.
