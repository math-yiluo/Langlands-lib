# Ordinary endoscopy and the relative Tamagawa coefficient

`ArthurKottwitzCoefficientStatement` specializes the [comparison of normalizations](Comparison.md) to a `StandardEndoscopicDatum` for a matrix L-group. Thus the matrix twist is the identity and the cocycle is trivial. It assumes [global elliptic data](Global.md), `IsReductiveModel` and [a diagonal Cartan](Outer.md) of the endoscopic dual. The Galois actions on the two centres may be nontrivial.

The claimed equality, with $H=G'$ and $O=\mathrm{Out}_G(H)$, is
\[
 i(G,H)=\iota(G,H)=\iota_{\rm KS}(G,H)
 =\tau_1(G)\tau_1(H)^{-1}|O|^{-1}>0,
 \qquad
 \tau_1(G)=\frac{|\pi_0(Z(\widehat G)^\Gamma)|}{|\ker^1(F,Z(\widehat G))|}.
\]
These are respectively the formulas of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue II*, VI.5.1 p. 693 and VI.6.2 p. 706, Arthur, *The Endoscopic Classification of Representations*, (3.2.4) pp. 135–136, Kottwitz–Shelstad, *Foundations of twisted endoscopy*, p. 115, and Kottwitz, *Stable trace formula: elliptic singular terms* (1986), §9.4 p. 393. The final expression uses the dual realization of $\Lambda(H,s,\eta)$ by the induced outer group, following Kottwitz–Shelstad (2.1.8) p. 19. This comparison is between the rational expressions in that common model. The [localization kernels](Centre.md) use continuous Galois cohomology.

More precisely the statement asserts that the induced lattice twist is the identity, $j=|\pi_0(\kappa_G)|=1$, the central lifting index is one, the barred automorphism order is $|O|$, and the ambient factor $a_G$ of Kottwitz–Shelstad, Lemma 6.4.B p. 97, is $\tau_1(G)$. In this specialization $Z(\widehat G)$ lies in $\widehat H$, and the [ordinary outer kernel](../../Endoscopy/Data/Out.md) is $\widehat H$. These are the reasons for both central simplifications.
