# The mixed sign comparison for the smaller packet

`Langlands.Endoscopy.CoTempered.mixedSign` proves [MixedSignStatement](MixedSign.md).
It gives the smaller-packet quotient in the proof of Lemma 7.6.2 on p. 135 of
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3. The argument
uses the diagonal transition on p. 96 and the factorization in Corollary 4.5.3
on p. 97. The three comparison statements and the two systems of operators
remain hypotheses.

## From the operators to the gamma products

Write $X=(P,L)$ and let $A$ be the distinguished occurrence in $P$. For
$Y=X,P$ let $e(Y)$ denote `MixedCross.sign` and let $k$ denote the index of
$A$ in $Y$. Put

$$
 G_i(B,z)=\gamma(\widehat X_i,{}^cB)(z),\qquad
 n_Y(B,z)=\left(\prod_{i\in Y,\ i\ne k} G_i(B,z)\right)^{-1}.
$$

Here the hat exchanges the two $\mathrm{SL}_2$ factors, and $A^A$ places the
diagonal restriction in the Arthur factor. The index set omits only the chosen
occurrence, even when its representation occurs again.

For a nonzero quotient scalar $\beta_Y$, `MixedSign.Operators.transition`
applies [MixedTransitionStatement](MixedTransition.md) to the given nonsplit
sequence and its comparison. The regularity hypothesis supplies nonvanishing
of $n_Y(\widehat A,z)$ near zero on the punctured domain. The first conclusion
of the comparison gives a holomorphic extension with value $e(Y)/\beta_Y$ for

$$
 \frac{n_Y(A^A,z)}{n_Y(\widehat A,z)}
 =\prod_{i\in Y,\ i\ne k}\frac{G_i(\widehat A,z)}{G_i(A^A,z)}.
$$

Lean proves this identity using `inv_div_inv` and `Finset.prod_div_distrib`.
Thus the extension applies to `MixedCross.transition` without evaluating
individual gamma factors at zero.

## Identifying the value

Let $\beta(s)=\beta_+(s)\beta_-(s)$ be `T.beta s`. Each factor squares to one, so the
scalars $\beta_X=\beta(0)$ and $\beta_P=\beta_+(s)$ are nonzero. Apply the preceding
argument to both families. With the common parity and temperedness away from
$k$, the first conclusion of [MixedCrossStatement](MixedCross.md) gives

$$
 \frac{e(X)}{e(P)e((L))}
 \frac{\gamma({}^c\widehat L,A^A)(z)}{\gamma({}^c\widehat L,\widehat A)(z)}
 \quad\text{with extended value}\quad
 \frac{\beta(0)}{\beta_+(s)e((L))}.
$$

Finally, [MixedPairingStatement](MixedPairing.md) applies to the two paired
packets using independence and ECR2 at the target. For the source occurrence
$j$ of multiplicity one and the target occurrence $b$ with the prescribed
dual label, it gives

$$
 \frac{\langle T.\mathrm{move}(s),b\rangle_y}{\langle s,j\rangle_x}
 =\frac{\beta(0)}{\beta(s)}.
$$

The hypothesis $\beta_-(s)=e((L))$ identifies this denominator with the product
in the extended value, as required.
