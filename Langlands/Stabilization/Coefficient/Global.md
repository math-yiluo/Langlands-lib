# Global endoscopic coefficients

## Domain and coordinates

Let $F$ be a number field, $\Gamma=\operatorname{Gal}(\bar F/F)$ and $H=G'$ the endoscopic group. The connected ambient group is denoted by $G$ here and by $G^0$ in Arthur's triplet notation. Use `GlobalData F D` for an elliptic [matrix datum](../../Endoscopy/Data/Basic.md) `D` with the following additional structure.

* The extension group $W$ maps continuously and densely into $\Gamma$. This permits the Galois realization as well as a Weil realization. The central cocycle $a$ is the one indexing `D`. In applications to a twisted space one uses the datum for its given twisting character, including the relevant local conditions. The coefficient does not take a further character argument.
* Both actual matrix centres have `CentreModel` coordinates. These are group isomorphisms to $\operatorname{Hom}(M,\mathbb C^\times)$ for finitely generated integral $\Gamma$-modules $M$ with open action kernel. The coordinates induce the given topology by evaluation. Conjugation by each lift of $w$ acts contragrediently through its Galois image. Thus they model the centres themselves, including their disconnected parts. For a based root datum the character module of the dual centre is the cocharacter lattice modulo the coroot span, as in [DualTorus](../../Endoscopy/DualTorus.md).
* Pullback by the matrix twist on the ambient centre acts on $M$ and descends compatibly to $X=M_\Gamma/(M_\Gamma)_{\mathrm{tors}}$. This is the character lattice of $(Z(\widehat G)^\Gamma)^0$. Denote the induced pullback on $X$ by $\theta$. The condition $\ker(\theta-1)^2=\ker(\theta-1)$ excludes a nontrivial Jordan block at one.

These are definitions on dual data. They use no choice of a cardinality or of an auxiliary finite group. They make sense independently of the construction of a dual realization from a group over $F$. The algebraic hypotheses for comparing the expressions, and the relationship between an ambient and a Levi datum, are separate from the evaluation of the formulas.

## Factors

Use the [matrix groups](Geometry.md) $Z=Z(\widehat G)$, $Z'=Z(\widehat H)$, $U=Z^\Gamma$, $V=(Z')^\Gamma$, $A=\operatorname{Aut}_{\widehat G}(H)$, $O=\mathrm{Out}_G(H)$ and $Z_1=Z\cap\widehat H$. Put
\[
 c(B)=|\pi_0(B)|,\quad b(G,H)=[V:U\cap V],\quad
 \kappa_G=(U^0)^{\widehat\theta},\quad \delta=c(U)c(V)^{-1}c(U^0\cap Z').
\]
Here $O$ is the **image** on outer automorphisms, implemented by `D.Out` on the dual side. For each centre write $r(Z)=|\ker^1(F,Z)|$ with the actual [continuous Galois localization kernel](Centre.md). Define
\[
 k(G,H)=r(Z')/r(Z),\qquad \tau_1(G)=c(U)/r(Z),\qquad \tau_1(H)=c(V)/r(Z').
\]
The `tau` terms compute components in the evaluation coordinates on fixed complex points. Cohomology instead uses the discrete module of complex points. These normalizations are those of Kottwitz, *Stable trace formula, cuspidal tempered terms* (1984), §3.4.1 p. 621 and (5.1.1) p. 625.

`quotientDet K` is the absolute determinant of $1-\theta$ on $(K\otimes X)/(K\otimes X)^\theta$. `j` takes $K=\mathbb Q$ so that all coefficients are exact rational numbers. The real version uses $K=\mathbb R$. This is the dual character convention for the determinant on $\mathfrak a_G/\mathfrak a_{\widetilde G}$ of Mœglin–Waldspurger (MW). Changing the sign of the difference leaves the absolute determinant unchanged. The determinant on a zero-dimensional quotient is one.

## The four expressions

* `mwCoefficient` uses MW, *Stabilisation de la formule des traces tordue*, vol. 2 (2016), VI.6.2 printed p. 706, recalling VI.5.1 p. 693. Precisely,
  \[
   i(\widetilde G,H)=j(\widetilde G)^{-1} c(A/\widehat H)^{-1} k(G,H)\delta.
  \]
  The first VI.5.1 expression on p. 693 is $j^{-1}|O|^{-1}\tau_1(G)c((Z/Z_1)^\Gamma)^{-1}c(U^0\cap Z_1)\tau_1(H)^{-1}$ in the central notation below.
* `arthurCoefficient` uses Arthur, *The Endoscopic Classification of Representations* (2013), (3.2.4) p. 135 with pp. 131, 133 and 136. It is
  \[
   \iota(G,H)=c(\kappa_G)^{-1} k(G,H)b(G,H)^{-1}|O|^{-1}.
  \]
  The order $b$ uses the bar in (3.2.2). The definition retains the component factor of (3.2.4) without making the substitution in (3.2.5).
* `kottwitzCoefficient` evaluates the ordinary formula of Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §9.4 p. 393, used in Theorem 9.6. It is $\tau_1(G)\tau_1(H)^{-1}\lambda^{-1}$. Here $\lambda=|\operatorname{Aut}(H,s,\eta)/H_{\mathrm{ad}}(F)|$ counts the induced outer automorphisms of the endoscopic triple. Its dual realization is $|O|$, the convention of Kottwitz–Shelstad (KS) §2.1, (2.1.8) p. 19. The intended specialization has trivial twist and trivial character.
* `ksAmbient` and `ksCoefficient` use KS, *Foundations of Twisted Endoscopy* (1999), Lemma 6.4.B p. 97 and §7.4 pp. 114–115, between (7.4.3) and (7.4.4). They are
  \[
    a_G=\tau_1(G)c((Z/Z_1)^\Gamma)^{-1}c(U^0\cap Z_1),\qquad
    \iota_{\rm KS}=a_G |O|^{-1}\tau_1(H)^{-1}.
  \]
  The fixed cosets are implemented by `centralQuotient`. For the adapted torus in KS and MW, $(\widehat T^{\widehat\theta})^0$ is a maximal torus of $\widehat H$, so its intersection with $Z$ is $Z_1$. Indeed $Z\cap\widehat H$ is central in $\widehat H$ and belongs to every maximal torus there. Also $U^0\cap Z_1=U^0\cap Z'$.

## Haar measures

Arthur pp. 128–129 allows a choice of invariant measure on $G^0(\mathbb A)/A^+_{G,\infty}$ in his notation, with counting measure on the rational points in passing to the automorphic quotient. For a central character datum the measure on $A^+_{G,\infty}$ is matched to that on $X_G$ by equal volumes of the quotients of $Z(G(\mathbb A))$ by $A^+_{G,\infty}Z(G(F))$ and by $X_G Z(G(F))$. He does not prescribe an absolute Tamagawa normalization here. His spectral determinant in (3.1.1) uses $\mathfrak a_M^G$.

KS §6.1 pp. 74–75 takes Tamagawa $dg$ on $G(\mathbb A)$ and $dg/da$ on quotienting by the twist-fixed real split factor. The measure $da$ gives covolume one in logarithmic coordinates to $\operatorname{Hom}((X^*(G)^\Gamma)^\theta,\mathbb Z)$. On the full real split factor $da_G$ uses $\operatorname{Hom}(X^*(G)^\Gamma,\mathbb Z)$. The integration in the remaining central directions uses $da_G/da$. The change of variables on these directions contributes $c_G=|\det(\theta-1\mid\mathfrak a_G/\mathfrak a_{\widetilde G})|$ on p. 75. Arthur p. 136 explains that the KS convention would use $\mathfrak a_M^{G^0}$ in (3.1.1). Thus the determinant in the coefficient must be tracked together with the spectral determinant. No additional scalar relating two arbitrarily chosen Haar measures is fixed by these definitions.

## Levi factors

Let $M'$ be endoscopic for a Levi $\widetilde M$ and let $H$ extend it. MW VI.4.4 p. 686 and VI.6.2 p. 706 give, in ambient-first argument order,
\[
 \texttt{iLevi}=i_{\widetilde M'}(\widetilde G,H)=b(G,H)^{-1}b(M,M'),\qquad
 \texttt{iPrimeLevi}=j(\widetilde G)^{-1}j(\widetilde M)i_{\widetilde M'}(\widetilde G,H).
\]
The first expression is set to zero for a nonelliptic extension, as in VI.4.4. The second takes elliptic global data. Its determinant adjustment corresponds to the changed summation in VI.6.2.
