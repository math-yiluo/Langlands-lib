# The ordinary term in the comparison of correction systems

`OrdinaryCorrectionLaws` links two descriptions of the perturbation sum in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1. The ordinary family appears in II.1.5, p. 194. The coefficient descent in II.1.7, p. 199, gives the sum estimated in (12), p. 203. In II.1.9 the scaled projection is (3), p. 209. The proof of (4), p. 210, uses the ordinary product and the same inner sum with relabelled Levis to obtain (5) and (6), p. 211.

Let $a$ be a Levi flat for the ambient roots $R$. The ordinary centralizer data consist of a finite set $U$ and vectors $\tau(\beta)$ on the corresponding root lines. Every nonzero restriction to $a$ of a root in $U$ must occur among the restrictions of $R$. For any $L\le a$, set $V_L=\{\beta\in R:\beta|_L=0\}$. On a parabolic of $V_L$ at $a$, the product over the positive restricted centralizer roots equals the product over the ambient parabolic with coefficients summed over restriction fibers of $U$. This identity holds for any fixed base function $b$.

At $\lambda=i\Lambda$ the factor for each **distinct** positive restriction $\alpha$ is

$$\exp\left(\frac{i}{2}\Lambda\left(\sum_{\beta\in U,\ \beta|_a=\alpha}
  \operatorname{pr}_a\tau(\beta)\right)\log b(\alpha)\right).$$

Here $\operatorname{pr}_a$ is orthogonal projection. The factor uses the half parameter of II.1.5. The identity in Lean allows any real-valued $b$ using `Real.log`. For the ordinary MW family at a parameter $t$ in general position, $b(\alpha)=|\alpha(t)-\alpha(t)^{-1}|_F$ with the residue-normalized absolute value. In the centralizer product positivity means that the restriction lies on a positive rational ray through a restriction from the parabolic.

Take a measured induction interval whose Levi spaces $A_k$ exhaust the flats below $a=A_\top$. Write $K=A_m$ and $L=A_r$ for $r\le m$. For a chamber $Q$ at $K$ in $V_L$, choose a chamber at $a$ containing the positive roots of $Q$ and evaluate its centralizer product on the spectral parameter extended by orthogonal projection to $K$. Denote this induced function by $c_Q$. The coefficient is the regular spectral value

$$w(K,L)=\lim_{\Lambda\to0}\sum_Q c_Q(i\Lambda)\theta_Q(i\Lambda)^{-1}.$$

`familyZeroValue` takes `limUnder` along the locus where every denominator is nonzero. For the simple root vectors $v$ of $Q$ in $K$, $\theta_Q(i\Lambda)$ is $\prod_v i\Lambda(v)$ divided by the Euclidean Gram volume of those vectors.

Suppose at the parameter in question that the root coefficients $r_k$ are the corresponding ambient zero values on the flats $A_k$ and the levels at $r\le m$ equal $J(A_r)$. The coefficient descent on p. 199 becomes

$$\operatorname{outerCoeff}(r)=\sum_{k\ge r}d_k\,r_k=w(K,L).$$

The factor $d_k$ is the absolute determinant of addition from $(a\cap K^\perp)\oplus(a\cap A_k^\perp)$ to $a\cap L^\perp$, zero unless addition is an isomorphism. In orthonormal coordinates the target measure pulls back to $d_k$ times the product of the two source measures. Consequently `phi` equals $\sum_{L\le K}w(K,L)J(L)$ over the ambient Levi flats. This is a pointwise identification. The existence of such interval charts and the quantitative limit estimate are separate questions.
