# The two-test regular orbital integral

J.-L. Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), V.1, pp. 61–62, defines a weight from the heights \(H_P(y)-H_{\bar P}(x)\). See [ArthurWeights](ArthurWeights.md) for the height and volume conventions. The remark on p. 62 uses the symmetry of this weight in \(x,y\).

`WeightedPairStatement` works over a nonarchimedean local field of characteristic zero with a connected reductive group, Arthur height data and a regular semisimple \(X\). Assume the stabilizer \(T=G_X(F)\) lies in the indicated Levi in the sense of `StabilizerInLevi`. For the quotient measure induced by the chosen group and stabilizer Haar measures, `regularWeightedPair` is
\[
 |D^G(X)|_F\int_{(T\backslash G)^2}
 f(\mathrm{Ad}(x^{-1})X) f'(\mathrm{Ad}(y^{-1})X) v_M(x,y)\,d\dot x\,d\dot y.
\]
Here \(G\) inside the integral denotes its rational points. The square of `lieDiscriminantFactor` supplies the full absolute discriminant. The statement asserts symmetry of `arthurTwo`, absolute integrability of `weightedPairIntegrand` and symmetry and complex bilinearity of the resulting integral. There is no conjugation of either test.

For a closed subgroup \(S\le T\) with compact \(S\backslash T\), use compatible measures on the three quotients as in [OrbitStages](OrbitStages.md). The statement gives the representative formula for `weightedPairOn` on every pair of cosets in \(S\backslash G\), absolute convergence, and equality of the discriminant-normalized integral there to `regularWeightedPair` times \(\operatorname{vol}(S\backslash T)^2\). This general measure comparison specializes to the domain of V.1 when \(X\) is elliptic in the Levi and \(S=A_M\). With volume one as in I.4, p. 45, the two expressions agree. The compactness and the compatible measures are explicit hypotheses of the comparison. The statement concerns fixed \(X\) and does not assert bounds as \(X\) varies.
