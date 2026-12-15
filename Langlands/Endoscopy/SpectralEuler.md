# Euler determinants for the gamma comparison

The analytic calculation of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Lemma 1.7.3, p. 26, uses a finite Laurent order at the shifted argument. To verify this input for determinant factors, use the spectral parameter of `Langlands.LocalFactor.Euler.Definitions` and the Euler polynomial of `Langlands.LocalFactor.WeilDeligne`. Compare the Frobenius conventions in Appendix F.1 and the shift by one in §1.7, p. 25.

For an endomorphism $A$ of a finite-dimensional complex vector space and real $q>1$ set
$$ D(s)=\det(1-q^{-s}A). $$
The definition `spectralReciprocal` packages the reciprocal using `ReciprocalEntire`. The function $D$ is entire by polynomial evaluation on an exponential. The polynomial has constant term one. By continuity it is nonzero at some $x\ne0$ near zero. Taking $s=-\log(x)/\log(q)$ gives $q^{-s}=x$, so $D$ is not identically zero. This argument works without a positive invariant form.

The function `spectralL` represents the reciprocal and agrees with `spectralFactorValue` on its regular domain. Values assigned at poles are irrelevant to the punctured germs. The results `shifted_meromorphic` and `shifted_finiteOrder` apply to every complex shift at every centre, by isolation of the zeros of the translated denominator. `spectral_reflection` gives the extension and sign of $L(1+s)/L(1-s)$. If $\varepsilon$ is nonvanishing on a punctured neighbourhood of zero, so is the ordinary gamma expression, by applying isolation to both Euler denominators and reflecting the second argument about $1/2$.

For a Weil–Deligne pair $\rho$, a normal subgroup $I$ and an element $\Phi$, `weilDeligneL` takes $A$ to be the operator induced by $\Phi$ on $(\ker N)^I$. Using the dual pair for the second factor gives exactly `WeilDeligne.spectralGammaExpression` with the same $\Phi$ and supplied $\varepsilon$. This comparison neither chooses a Frobenius convention nor constructs the epsilon factor. Equality of ordinary gamma factors for different parameters and the identification of the dual L-factor under conjugate self-duality are separate inputs to `GammaSignStatement`.
