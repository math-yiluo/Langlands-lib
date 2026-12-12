# The nilradical Lang map under an injective differential

Let \(N\) be the nilradical subgroup of a parabolic pair, with Lie algebra \(\mathfrak n\), and let \(z\) be an element of the Levi subgroup. The Lang map
\[
L_z(u)=z^{-1}uzu^{-1}
\]
of `ParabolicPair.nilradicalLangMap` has differential `ParabolicPair.nilradicalLangLinear z`, that is \(\operatorname{Ad}(z^{-1})|_{\mathfrak n}-I\), at the identity. The modules `ParabolicNilradicalLangMap` and `ParabolicNilradicalLangHaar` prove that \(L_z\) is a homeomorphism and compute its Haar Jacobian when the group has connected real points and \(z\) is regular. Those two hypotheses enter their proofs only through the injectivity of this differential (`ParabolicPair.injective_nilradicalLangLinear`). This module proves the same results with that injectivity as the only hypothesis.

So it applies to elements such as \(z\in H\) of a Cartan subgroup on which no root character of the roots of \(\mathfrak n\) takes the value \(1\), for groups whose real points need not be connected.

## Results

For `hinj : Function.Injective (P.nilradicalLangLinear z)`:

- `ParabolicPair.bijective_nilradicalLangCoordinates_of_injective`: the Lang map is bijective in the exponential coordinates of \(N\).
- `ParabolicPair.nilradicalLangHomeomorphOfInjective`: \(L_z\) as a homeomorphism of \(N\); `nilradicalLangHomeomorphOfInjective_apply` evaluates it.
- `ParabolicPair.map_nilradicalLangHomeomorphOfInjective_symm`: for every left Haar measure \(\mu\) on \(N\),
\[
(L_z^{-1})_*\mu=\left|\det\left(\operatorname{Ad}(z^{-1})|_{\mathfrak n}-I\right)\right|\mu,
\]
the multiplier being `ParabolicPair.nilradicalLangJacobian z`.
- `lintegral_nilradicalLangSubstitution_of_injective` and `integral_nilradicalLangSubstitution_of_injective`:
\[
\int_N f(n)\,dn=\left|\det\left(\operatorname{Ad}(z^{-1})|_{\mathfrak n}-I\right)\right|\int_N f(L_z(u))\,du
\]
for nonnegative and for Bochner integrals.
- `integrable_nilradicalLangSubstitution_of_injective_iff`: composition with \(L_z\) preserves integrability.

## Proof

The proofs follow those of `ParabolicNilradicalLangMap` and `ParabolicNilradicalLangHaar` line by line, with the injectivity hypothesis in place of connectedness and regularity. Those modules keep their auxiliary lemmas private, so the ones needed here are repeated as private declarations.

Bijectivity. The inverse function theorem, applied to the smooth map `nilradicalLangCoordinates z` with invertible differential at \(0\), gives a local homeomorphism near \(0\). Conjugation by \(a\) commutes with \(L_z\) when \(a\) commutes with \(z\). The powers \(a_m=\exp(mH_0)^{-1}\) of the defining split element commute with every Levi element, and \(\operatorname{Ad}(a_m)\) contracts every vector of \(\mathfrak n\) to \(0\). Conjugating by some \(a_m\) therefore moves any two points, or any target point, into the local chart. This gives injectivity and surjectivity. The inverse is smooth: near \(0\) it is the local inverse, and elsewhere it is the local inverse composed with translations in \(N\), through \(L_z(vu)=(z^{-1}vz)L_z(u)v^{-1}\).

Haar Jacobian. Haar measure on \(N\) is right invariant (`ParabolicPair.isMulRightInvariant_nilradical`). With the translation identity above, the pushforward \((L_z^{-1})_*\mu\) is left invariant, so it is a scalar multiple \(c\mu\). In exponential coordinates, `IsExpLieAlgebra.exists_isChartDensity_leftJacobian` gives a continuous chart density \(\delta\) with \(\delta(0)>0\). Reparametrizing by \(L_z\) multiplies the density by \(|\det dL_z|\), whose value at \(0\) is \(|\det(\operatorname{Ad}(z^{-1})|_{\mathfrak n}-I)|\). The pushforward identity multiplies the same density by \(c\). Uniqueness of continuous chart densities near \(0\) identifies the two factors. The substitution formulas follow by mapping the integrals through the homeomorphism \(L_z^{-1}\), and integrability is preserved because the multiplier is positive by injectivity.
