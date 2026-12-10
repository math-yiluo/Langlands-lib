# Haar measure under the nilradical Lang map

Let \(N\) be the nilradical subgroup with Lie algebra \(\mathfrak n\), and let \(z\) be a regular element of the Levi subgroup. For connected real points the map
\[
L_z(u)=z^{-1}uz u^{-1}
\]
is a homeomorphism of \(N\) by `ParabolicNilradicalLangMap`. For any left Haar measure \(\mu\) on \(N\), `ParabolicPair.map_nilradicalLangHomeomorph_symm` gives
\[
(L_z^{-1})_*\mu =
\left|\det\!\left(\operatorname{Ad}(z^{-1})|_{\mathfrak n}-I\right)\right|\mu .
\]
The multiplier `ParabolicPair.nilradicalLangJacobian` is the absolute determinant displayed above. Substitution \(n=L_z(u)\) in the inducing integral replaces \(zn\) by \(uzu^{-1}\) and multiplies the measure in the \(u\) variable by this factor.

The modular character is invariant under automorphisms of \(N\). Conjugating repeatedly by the inverse of the defining split element takes every \(u\) to the identity, so continuity forces the modular character to be one. This proves `ParabolicPair.isMulRightInvariant_nilradical`. The identity
\[
L_z(vu)=(z^{-1}vz)L_z(u)v^{-1}
\]
then makes \((L_z^{-1})_*\mu\) left invariant. Local finiteness follows from the homeomorphism, so Haar uniqueness gives a scalar multiple of \(\mu\).

The linear realization identifies \(N\) with the closed contraction subgroup in the ambient units. `IsExpLieAlgebra.exists_isChartDensity_leftJacobian` gives a continuous chart density positive at the origin of exponential coordinates, where the left-trivialized exponential derivative is the identity. In the same coordinates, reparametrization by the Lang map multiplies the density at the origin by the absolute determinant of `ParabolicPair.nilradicalLangLinear`. The pushforward identity also multiplies that density by the Haar scalar. Equality of continuous densities on an open neighborhood of the origin identifies the two factors.

`lintegral_nilradicalLangSubstitution` and `integral_nilradicalLangSubstitution` give the change of variables for nonnegative and Bochner integrals. `integrable_nilradicalLangSubstitution_iff` uses invertibility of the differential to show that composition with \(L_z\) preserves integrability.
