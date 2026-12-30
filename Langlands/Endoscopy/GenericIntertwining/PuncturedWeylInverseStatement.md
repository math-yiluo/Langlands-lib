# Inversion on punctured parameter curves

`PuncturedWeylInverseStatement` refines the inverse specialization of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §1.7, Proposition 1.7.2 and §A.6. The refinement is a consequence of analytic continuation. In particular, a dense open set in several variables alone need not contain any part of a given line.

## Data

Let $D,E$ be parabolic decompositions in a locally compact nonarchimedean group, $r:D\to E$ and $s:E\to D$ lifts with representatives in a compact open subgroup $K$, and $q$ a lift product with direct lift $t$ represented by $1$. Write $\sigma_z$ for the inducing family on the Levi of $D$, with $z\in\mathbf C^\iota$ for a finite index type, and $\tau_z=r\sigma_z$. The parabolic sets $S,T$ contain $D,r^*E$ and $E,s^*D$, respectively. Assume continuity of the projection of $D$, admissibility of $\sigma_0$, and the compact cover $G=P_Q K$ and flat extension property for every $Q\in S$.

Assume `SourceAxisLaws` for the continued same-Levi values on $S$, and `LiftProduct.IsMeromorphicProduct` for $q$ with direct multiplier $c(z)=1$. These are the product inputs of `MeromorphicWeylInverseStatement`. Additionally the integral families $I,I'$ are `MeromorphicOn` their respective parabolic sets. The Weyl multipliers $c_1,c_2$ are entire, and each of the two reciprocal normalizers $R_z(D,r^*E)^{-1}$ and $R'_z(E,s^*D)^{-1}$ is a quotient of entire functions wherever its denominator is nonzero. Each denominator is nonzero somewhere. These scalar hypotheses have the form of `PadicWeylScalarAnalyticStatement` for the classical groups.

## Uniform conclusion

Let $A_z$ be the normalized Weyl operator for $r$ using $R_z^{-1}I_z$ and $c_1(z)$. Let $L_z$ be the operator for $s$ using $(R'_z)^{-1}I'_z$ and $c_2(z)$ followed by induction of `q.cast` and an identification $e_z:t\sigma_z\simeq\sigma_z$ acting by the identity on inducing vectors. Both operators here use the quotients themselves.

There are entire denominators $d,d'$ with $dd'$ nonzero somewhere. For every flat input $f_z$, on $d(z)\ne0$ the section $d(z) A_z f_z$ is a finite sum of flat output sections with entire scalar coefficients. The corresponding assertion holds for $d'$ and $L$. The denominators are independent of all input sections. On $d(z)d'(z)\ne0$ both $L_z A_z$ and $A_z L_z$ are the respective identities.

For any entire $\gamma:\mathbf C\to\mathbf C^\iota$ with $d(\gamma(x))d'(\gamma(x))\ne0$ at some $x$, the denominators are nonzero and the two identities hold on a punctured neighborhood of every $x_0\in\mathbf C$. The neighborhood works simultaneously for all sections. The condition on $\gamma$ holds automatically for a surjective curve, in particular the usual line for a single block. The assertion assigns no quotient value at a zero of a denominator. Regular values on the imaginary axis are addressed separately by `MeromorphicWeylInverseStatement`.
