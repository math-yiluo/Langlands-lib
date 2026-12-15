# Products of modified gamma quotients at zero

The product in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3, Proposition 4.5.2, motivates retaining the explicit sign from the Laurent expansion in Lemma 1.7.3. For an L-parameter $X$, `artinOrder` is the order at zero of $z\mapsto L(1+z,X)$ for the common-closure Artin pair. A pole contributes a negative order. The spectral Euler denominator gives finiteness, and the formula for the operator on inertia-fixed vectors in the monodromy kernel proves independence of the geometric Frobenius lift.

For a finite family of pairs $(X_i,Y_i)$ with matching dimensions within each pair, `normalizedGamma_product_order` proves the holomorphic extension at zero of

$$\prod_{i\in I}\frac{\gamma_A(z,X_i,\psi)}{\gamma_A(z,Y_i,\psi)}$$

with value $(-1)^{\sum_{i\in I}(\texttt{artinOrder}(X_i)-\texttt{artinOrder}(Y_i))}$. This sign depends only on the indicated L-factors, independent of the common additive character and measure. Each pair requires conjugate pairings for a fixed norm-preserving Weil automorphism and an intertwiner of the two infinitesimal parameters. Taking the identity automorphism gives ordinary self-duality. Both the individual and product results assume `WDCorrectionSubquotientStatement` and `GammaSignStatement`.

The proof applies `modifiedGamma_sign` with the normalized system and the pair equivalences supplied by the pairings and the intertwiner. The resulting order formula survives multiplication by induction on the finite set. Multiply the analytic representatives of the punctured germs and use the integer power law for the nonzero base $-1$. This also handles an empty product. The conclusion concerns the continued values of the quotients and makes no assertion about the packet scalar in Proposition 4.5.2.
