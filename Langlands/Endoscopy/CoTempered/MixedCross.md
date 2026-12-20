# The gamma quotient for one mixed summand

`MixedCrossStatement` is a conditional analytic calculation for the application of Corollary 4.5.3 to the smaller parameter in Lemma 7.6.2 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local Intertwining Relations and Co-tempered A-packets of Classical Groups*, arXiv:2410.13504v3, printed pp. 94–97 and 135. It isolates the step following the comparison of the two twisted actions on p. 96.

Take a family $X$ of $m+1$ nonarchimedean A-representations of common parity over $E$, with $E=F$ or $E/F$ quadratic. A lift in the quadratic case specifies conjugation $c$. Write $P$ for the first $m$ terms, $T$ for the last and $A=X_k$ for a chosen term of $P$. All terms other than $A$ are tempered. In the intended application $X$ represents $\widehat{\psi'}$, $T=\phi_{\rm GL}$ and $A=\rho_1\boxtimes S_{2x}\boxtimes S_2$. The analytic statement puts no length condition on $A$.

For a subfamily $Y$ let $e(Y)=(-1)^{r(Y)}$ where $r(Y)$ counts pairs under conjugate duality in the combined multiset of infinitesimal Weil classes. Use ordinary duality when $E=F$. Write $\widehat B$ for interchange of the two $\mathrm{SL}_2$ factors and $B^A$ for inflation of the diagonal restriction in the Arthur factor. Write $\gamma(B,C)$ for `normalizedGamma` on the tensor of the associated L-representations in that order. All factors use one additive character and one Haar measure.

Suppose $\beta,\beta_+$ are nonzero. For $Y=X,P$ assume the respective products

$$
 D_Y=\prod_{i\in Y,\ i\ne k}
 \frac{\gamma(\widehat X_i,c\widehat A)}{\gamma(\widehat X_i,cA^A)}
$$

extend holomorphically to zero with values $e(X)/\beta$ and $e(P)/\beta_+$. The indices in this product distinguish repeated summands. The two values encode the diagonal transition in the proof of Proposition 4.5.2 combined with the tempered sign formula. Their identification for actual twisted actions requires separate representation theory.

The conclusion is a holomorphic extension of

$$
 \frac{e(X)}{e(P)e(\{T\})}
 \frac{\gamma(c\widehat T,A^A)}{\gamma(c\widehat T,\widehat A)}
 \quad\text{with value}\quad \frac{\beta}{\beta_+e(\{T\})}.
$$

For a quadratic extension the `signedCrossProduct` of the classes for the split $P,\{T\}$ also extends with this value. This form comes from the plus and minus decomposition in Corollary 4.5.3. In the single quotient the conjugated GL term comes first as on p. 135. The quotient corresponds to $D_P/D_X$ after changing tensor order and moving conjugation in the ratio. All extensions use punctured germs, so no value of a meromorphic factor at the origin is used in cancellation. The identification of the beta quotient with a ratio of packet pairings is separate.
