# The p-adic normalization identity in Shahidi's flat model

Mœglin and Waldspurger define the determinant twists, the intertwining integral \(M\) for the self-dual field measure, the Rankin–Selberg inversion product \(r\), and the normalization \(N=r^{-1}M\) in *Le spectre résiduel de GL(n)*, §I.1, printed pp. 606–607. [Mœglin–Waldspurger](https://www.numdam.org/item/ASENS_1989_4_22_4_605_0/)

Shahidi describes the two-block parabolic in §0, printed p. 71. On p. 72 he gives the block-swap matrix and defines the unsigned intertwining integral \(A\) in (0.1). [Shahidi, *Fourier transforms of intertwining operators and Plancherel measures for GL(n)*, Amer. J. Math. 106 (1984), 67–111](https://doi.org/10.2307/2374430)

For block ranks \(M=m+1\) and \(N=n+1\), the covariance display on p. 72 has determinant exponents \(z/2+N/4\) and \(-z/2-M/4\). The positive half-modulus has exponents \(N/2\) and \(-M/2\), so extracting it from the printed display leaves \(z/2-N/4\) and \(-z/2+M/4\). The module `Langlands.Representation.Shahidi.Induction` uses the normalized covariance exponents \((z+N)/2\) and \(-(z+M)/2\), which combine that half-modulus with the balanced parameter \(b(z)=(z/2,-z/2)\). Shahidi's equal-rank calculation in Lemma 2.2, printed p. 84, supports this interpretation. When \(M=N\), the diagonal factor \(\operatorname{diag}(-a,a^{-1})\) contributes \(|\det a|^{z+N}\) under the normalized covariance. The measure term contributes \(|\det a|^{-2N}\,da\), giving the power \(z-N\) in the lemma. Applying the printed p. 72 exponents in this calculation gives \(z-3N/2\).

`CocycleShahidiSource` implements the balanced equivalences for the normalized covariance, and `CocycleShahidiIntegral` compares the signed integral with the unsigned formula (0.1).

`ShahidiFlatNormalizedComparisonStatement` uses the pair-factor data, the unnormalized presentation for the self-dual measure \(\nu\), and the cleared identity from `IsNormalizedPresentation`. For ranks \(m+1,n+1\), let \(c=\omega_0(-1)^{-(n+1)}\). The theorem `shahidiFlatNormalizedComparison` proves \(c\ne0\) and obtains a right half-plane on which every Shahidi source section \(f\) is in the domain of \(A\) for the product of \(\nu\) on the rectangular matrix space. It proves

\[
  \bigl(r_{\rm den}(b(z))P.\mathrm{denAt}(b(z))\bigr)\cdot (Af)(g)
    =
    \bigl(c\,r_{\rm num}(b(z))\bigr)\cdot
      \Phi_{z,g}\bigl(P.\mathrm{num}(b(z))\widetilde f\bigr).
\]

Here \(\widetilde f\) is the inverse image of \(f\) in the balanced source induction and \(\Phi_{z,g}\) is `balancedShahidiTargetEvaluation`, evaluation after the balanced target equivalence in the swapped tensor order. The unnormalized presentation gives a convergent integral because the block swap has only one inversion and its exponent difference is \(z\). `signedIntertwiningIntegral_to_shahidi` supplies a representing vector for each weak integral of \(f\). Uniqueness by the smooth dual and Shahidi's target flip identify \((Af)(g)\) with \(c\) times the evaluation of the unnormalized presentation. The proof cancels \(P_0.\mathrm{denAt}(b(z))\) in the cleared identity using its nonvanishing throughout this half-plane.

On a flat family the compact restrictions of the balanced source sections agree. The two tensor equivalences identify the block permutation with the flip, and the target tensor equivalence is independent of \(z\). This gives parameter independence of the source tensor equivalence, so flatness in Shahidi coordinates implies flatness in the normalized compact chart. At the resulting fixed chart input the numerator is a finite sum of fixed chart vectors with entire coefficients. For \(g=qk\) in an Iwasawa decomposition, parabolic covariance evaluates each of these vectors at \(k\) and applies the inducing action at zero and the fixed target tensor equivalence. The additional determinant twist of \(q\) is entire in \(z\), since it is a finite product of fixed positive bases raised to linear exponents. Thus \(\Phi_{z,g}\) applied to the numerator is a finite sum of fixed vectors in the swapped tensor space with entire scalar coefficients. The denominator is an entire regular function evaluated along the balanced complex line.
