# Uniform projections on real K-space tests from imaginary identities

`ImaginaryCompactTransferStatement` gives a linear choice of the simultaneous truncations in the proof of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.4–5, pp. 461–464. It applies the continuation of IV.1.4 and the character identity of IV.3.3 using the following hypotheses, in fixed Haar coordinates.

* A real K-space and its auxiliary diagram have component rows satisfying `RegularMatching` at each target, with affine structure morphisms upstairs. Choose maximal compact subgroups separately for the components and for the auxiliary groups.
* The smooth compactly supported tests on each source component have a `TraceModel` with a `BlockPresentation` for a common root pairing and twist with finite fixed Weyl group. These inputs include the ordinary Paley–Wiener image, interpolation, type comparison data and shifted character labels. Each auxiliary parameter space is identified equivariantly with the common space of fixed forms, relative to an inclusion of groups. Write $q_d$ for the resulting map on orbits.
* On the auxiliary tests with central character condition take `StableTwists`, including an ordinary trace model, expansions of the imaginary evaluations at their indicated auxiliary types and detection of the orbital kernel. For each datum $d$, index $j$ and component $i$ assume a single row in `twistSpan` of ambient type $q_d(\nu_j)$ giving the raw auxiliary evaluation on every normalized pair of matching tests at every imaginary twist. A zero row is allowed.

There is a unique family of continuous linear transfers satisfying the common orbital equations. For these transfers `Control` holds. Tests of finite compact type have transfers represented by tests of finite compact type. For each finite bound on source types the target bounds can be chosen uniformly. Conversely, for prescribed finite bounds at all targets, one source bound suffices to replace any test whose transfers satisfy those bounds while preserving the entire tuple. The reverse assertion concerns the simultaneous image.

More precisely, there is one system `TypeProjectors` of linear operators $\pi_s$ on source tests for all finite sets of ambient types $s$. It cuts the combined ordinary transform to $s$. For every entire realization $\Psi_d$ of the stable coordinates and every twist $z$, the transfer $T_d$ from tests satisfies

$$\Psi_d(T_d(\pi_s f))(j,z)=\mathbf{1}_{q_d(\nu_j)\in s}\,\Psi_d(T_d f)(j,z).$$

For any tuple of finite target bounds, a single $s$ works for every eligible $f$, giving $T_d(\pi_s f)=T_d f$ for all $d$. The output has left and right compact types in the union of the projectors' bounds for the singletons in $s$. The operators are algebraic and no continuity of these choices is asserted.

The imaginary identities extend to matching pairs at all twists by `RealMatchedTwists` and `StableTwistCoordinates`. The sum of component expansions has the same ambient type, so truncation multiplies the entire transfer coordinate by the displayed indicator. The union of the ambient images of the finitely many target support bounds gives the desired $s$. The statement assumes the representation-theoretic inputs above and does not construct the imaginary character identities.
