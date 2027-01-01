# Extension and uniqueness across the triple cone

`Langlands.Endoscopy.LieTrace.coneExtension` proves `ConeExtensionStatement` from `ConicGermReduction`. Let $Y$ be the positive-dimensional finite-dimensional Lie algebra over the nonarchimedean local field $F$ of characteristic zero in that statement. Its radical equals its center, which is zero. Cartan's criterion therefore gives a nondegenerate Killing form. Finite-dimensional coordinates give the Hausdorff, local compactness, second countability and total disconnectedness properties used in the proof.

For the given distribution $D$ with `InnerActions`, take $t\in F^\times$ with $t^n\to 0$, let $q$ be its Haar modulus, and suppose $|c|\le q^{\dim Y}$. The defect in the statement satisfies

$$D(f(t^{-2}\,\cdot))=E(f)+cD(f).$$

`Cone.all_points` in `ConeLocal` extends local integrable densities across the triple cone by descending adjoint rank. In a transverse chart, the two dilation volume factors convert the coefficient to one of modulus $q^{-r}|c|<1$, where $r$ is the adjoint rank. `ConeSeries` sums the resulting recurrence using the defect and the outer annulus. Applying this argument with the prescribed additive Haar measure proves the first implication, assuming local densities for $D$ off the cone and for $E$ everywhere.

For the second implication, use zero as the reference measure for densities, keeping the Haar measure for the change of variables. The condition $E=0$ gives a zero density everywhere for $E$. By `ConicHowe.isClosed_tripleCone` the complement of the cone is open. Any test supported there vanishes on the cone, so the support hypothesis on $D$ gives a zero density on that complement. The same induction yields densities for $D$ everywhere relative to zero. `Cone.zero_of_density` glues these representations on the compact clopen support of each test, proving $D=0$.
