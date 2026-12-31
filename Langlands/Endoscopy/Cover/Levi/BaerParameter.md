# Parameters of the Baer product of genuine characters

`LeviBaerParameterStatement` is a consequence of the normalization and
equivariance in Kaletha, *On L-embeddings and double covers of tori over
local fields*, Amer. J. Math. **148** (2026), Theorem 3.4.3 and its proof,
Definition 3.4.5 and Lemma 3.4.7, pp. 1244–1246. It uses the partition
of factors in the proof of Proposition 6.3.1, p. 1282, with the character
product of Remark 6.4.6, pp. 1284–1285
(`kaletha-tori-double-covers-2026`, SHA-256
`7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).

On one commutative group scheme $T$ over $F$ take three cover data
$A,B,D$ over the same $K/F$ with a signed, equivariant, label-preserving
partition $I\sqcup J\simeq R$. In the application $T=S$, the two parts
are the roots in $M$ and the complementary roots, and $R$ is the full
root set. Assume a continuous surjective homomorphism
$$
m:\widetilde T_A\times_{T(F)}\widetilde T_B\longrightarrow\widetilde T_D
$$
over $T(F)$. Assume continuous χ-data on $D$ and genuine characters
$\alpha_0,\beta_0,\theta_0$ given by the restricted and full χ-formulas
with $\theta_0(m(x,y))=\alpha_0(x)\beta_0(y)$.

Use Tits systems $U,V,P$, a continuous homomorphism $q$ from a group $W$
with topology to the Galois automorphisms, a reciprocity family `art`
and a homomorphism $L$ from ordinary cocycles to continuous characters of
$T(F)$. Assume Weil choices exist on the two parts. Assume the three
families of bijections $C_1,C_2,C$ to parameter classes satisfy
`IsCorrespondence` for the same $q$, `art` and $L$. These hypotheses
allow arbitrary topologies on the fields for which the given laws hold.
The construction of $m$ and the local correspondence are separate inputs.

Take gauges $a,b,p$ with $p$ restricting to $a,b$. For arbitrary genuine
characters $\alpha,\beta$, choose lifts $\phi,\psi$ of their parameter
classes at $a,b$. Write $r(w)=\phi(w)_{\rm left}\psi(w)_{\rm left}$.
There is a unique genuine character $\theta$ satisfying
$$
\theta(m(x,y))=\alpha(x)\beta(y).
$$
This equality for all pairs characterizes exactly those $\theta$ for
which $C(p,\theta)$ has a unique lift with left coordinate $r$. For
any other gauge $p'$ and any lift $\omega$ of $C(p',\theta)$ the same
test is equivalent to existence of a single element $z$ of the analytic
dual with
$$
\omega(w)_{\rm left}
=z\,r(w)\,D.\mathrm{gaugeChange}(p,p',q(w))\,{}^{q(w)}\!z^{-1}
\qquad(w\in W).
$$

Indeed, joining the two Weil choices multiplies the χ-cochains by
`LeviPartitionStatement`. Divide the two given lifts by their normalized
χ-lifts in the left coordinate. The equal multipliers cancel within
each ratio, yielding two ordinary cocycles. Equivariance and injectivity
of the correspondences identify the character twists by their images
under $L$. Twisting the full χ-lift by the product of the ratios gives
$r$ and the displayed character formula since $L$ is multiplicative.
Surjectivity of $m$ gives uniqueness of the character. The right
coordinate is fixed by $q$, so the left coordinate determines a lift.
Injectivity of $C(p,-)$ gives the converse. Transition to $p'$ and
conjugacy in the parameter class give the last criterion.
