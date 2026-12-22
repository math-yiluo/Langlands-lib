# The global factors in the ordinary Levi rearrangement

`OrdinaryLeviWeightsStatement` expresses the count of `LeviRearrangementStatement` in the global normalization of `Langlands.Stabilization.Coefficient.Global`. This is a derived form of Lemma 10.2 of James Arthur, *A stable trace formula I. General expansions*, pp. 133–134, where the extra global factor is compared before applying the local count.

Consider a pair consisting of an elliptic datum $D$ for $G^*$ and an elliptic datum $E$ for $R$, with $R'$ a Levi of $G'$. Use ordinary matrix data over the same group of lifts, with `GlobalData` denoted by $A,B$ respectively. Write $c_G,c_R$ for the corresponding barred centre orders. `OrdinaryLeviWeights` supplies the identifications of these orders, bijections for the two outer automorphism sets with the counting groups, and the kernel factor $k(A)$ on the pair. Global Levi descent $k(A)=k(B)$ is a hypothesis as in the proof of Lemma 10.2. These inputs identify the numerical invariants of the given pair. The construction of the pair and its orbit labels is external.

The three assertions for this pair are

$$
 \iota(G^*,G')=\frac{k(A)}{c_G |\operatorname{Out}_{G^*}(G')|},\qquad
 \iota(R,R')=\frac{k(A)}{c_R |\operatorname{Out}_R(R')|},\qquad
 \iota_{R'}(G^*,G')=\frac{c_R}{c_G}.
$$

The first two left sides are `arthurCoefficient A` and `arthurCoefficient B`. The third is `iLevi D E` on the elliptic pair. All three rational numbers are cast to complex numbers. In particular the barred centre order of the ambient datum is the **denominator** of the extension factor.

The second assertion applies the two orbit identifications in `LeviRearrangement` to a finitely supported family of complex values on pair classes. On the left the multiplier is the first coefficient times the Weyl ratio for $R'$ in $G'$. On the right it is the Weyl ratio for $R$ in $G^*$ times the second and third coefficients. The result includes finiteness of both families on the original labels and equality of their sums. It concerns the elliptic terms of the rearrangement.
