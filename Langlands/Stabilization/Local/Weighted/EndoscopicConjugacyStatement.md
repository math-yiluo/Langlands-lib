# Conjugation of parameters and coefficients

`EndoscopicConjugacyLaws` separates the two matrix calculations of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, II.1.13, pp. 232–233. It uses the matrix datum of `Langlands.Endoscopy.Data.Basic` and the fixed centers in `Langlands.Stabilization.Coefficient.Geometry`.

First take the datum on the Levi. Suppose $x$ normalizes its extension group, commutes with the values of the datum's cocycle and satisfies $x\tilde\zeta x^{-1}=z\tilde\zeta$ for $z$ in the dual center. Commutation with the cocycle reflects the choice of values in the ambient center in II.1.12. The first conclusion is $z\in Z(\hat M)^{\Gamma_F}$, as in II.1.13(1). In particular the matrix $x$ need not belong to $\hat M$.

Suppose conjugation by $x$ induces an automorphism $\alpha$ of the fixed center and preserves a normal subgroup $N$ of it. Then conjugation permutes the parameters $t\tilde\zeta$ indexed by that center modulo $N$. The conclusion gives a representative $u$ of the image class for each $t$, with $x(t\tilde\zeta)x^{-1}=u\tilde\zeta$. This applies to the quotient convention of the remark in II.1.12 with $N=Z(\hat G)^{\Gamma_F}(1-\hat\theta)Z(\hat M)^{\Gamma_F}$ when its invariance is given.

For the second calculation take the datum on the ambient group. Equivalence by a matrix in the dual group preserves ellipticity and the index of the intersection with the ambient center inside the fixed endoscopic center. Consequently the endoscopic factors agree for every source index. This is the coefficient assertion in the change of variables. Compatibility of the stable integrals and test transfers is a separate input.
