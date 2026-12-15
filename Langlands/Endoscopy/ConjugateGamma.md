# Conjugate self-duality and the modified gamma quotient

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and co-tempered A-packets*, arXiv:2410.13504v3, §1.7, pp. 25–26, define the modified factor and prove Lemma 1.7.3 for representations of $W_E\times\mathrm{SL}_2(\mathbb C)$. This module derives a conditional version on the Weil–Deligne side. It uses the common-closure conventions of `MonodromyGamma`.

For a finite intermediate extension $E$ of a $p$-adic field, let $c$ be any norm-preserving automorphism of the Weil subgroup fixing $E$. This includes the identity. For a pair $A=(V,\rho,N)$, `conjugatePair` has action $\rho\circ c$ and unchanged $N$. Preservation of the norm gives the required covariance. It implies preservation of degree and therefore of inertia and of the coset of a chosen geometric Frobenius lift $\Phi$.

`pairL` represents the reciprocal Euler determinant on $(\ker N)^I$. Given an equivalence $A^\vee\simeq A^c$ of pairs, `pairL_dual` identifies the dual L-factor with this one. The proof transports the kernel Euler polynomial along $c$ and uses equality of the operators of $\Phi$ and $c(\Phi)$ on inertia invariants.

Take an epsilon system satisfying `NonabelianSystem.IsSystem` with reciprocity data, and fix an additive character and Haar measure. `modifiedGamma` uses the quotient-corrected epsilon from this system and is represented by
\[
 \gamma_A(s,A)=\epsilon(s,A)\frac{L(1+s,A)}{L(s,A)}.
\]
For two continuous underlying Weil representations that are isomorphic, assume that both pairs $A,B$ have the indicated duality for the same $c$. The theorem `modifiedGamma_sign` takes `WDCorrectionSubquotientStatement` and `GammaSignStatement` as additional premises. It concludes that $\gamma_A(s,A)/\gamma_A(s,B)$ on a punctured neighborhood of zero has a holomorphic extension with value
\[
 (-1)^{m_A-m_B}\in\{1,-1\},\qquad m_A=\operatorname{ord}_{s=0}L(1+s,A),\quad m_B=\operatorname{ord}_{s=0}L(1+s,B).
\]
`SpectralEuler` supplies meromorphicity and finite order of the shifted factors. The ordinary gamma germs agree by `gammaExpression_eq_of_underlyingEquiv` under the factorization premise. They are eventually nonzero by the spectral denominator calculation and the unit-valued epsilon. These facts and `pairL_dual` supply the hypotheses of the analytic sign comparison. The result leaves the construction of pairs from the two group representations, the epsilon system, and the proofs of the two stated premises separate.
