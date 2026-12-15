# Ordinary gamma germs and the underlying Weil representation

The proof of Lemma 1.7.3 in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, p. 26, identifies ordinary gamma factors via the general linear correspondence. Here the comparison is derived on the Weil–Deligne side using `MonodromyPairing` and the quotient determinant correction of Tate, *Number theoretic background*, §4.1.6, p. 21.

Work with a finite intermediate extension $E$ of a $p$-adic field $F$ in the common closure. Take the reciprocity family, nonabelian epsilon system satisfying `NonabelianSystem.IsSystem`, additive character, Haar measure and geometric Frobenius lift of `CommonClosureGammaAnalytic.gammaExpression` as inputs. The system supplies the epsilon values. The proof also takes `WDCorrectionSubquotientStatement` as a hypothesis, using its Euler polynomial clause. No existence theorem for the system or factorization proof is included here.

Let $A=(V,\rho,N)$ be a pair with continuous underlying Weil representation. The group fixing $E$ is open and closed. Its inertia is the inverse image of base inertia under the closed embedding into the base Weil group, hence compact and open. Nonarchimedeanness passes to these subgroups. The bundled continuity criterion now gives finite inertia image. The norm is trivial on inertia by the degree formula, and a geometric Frobenius $\Phi$ has norm $q^{-1}$ for $q$ the residue cardinality of $E$.

Write $D_V(s), D_K(s), D_Q(s)$ for the Euler determinants at $q^{-s}$ on $V^I$, $(\ker N)^I$ and their quotient. Primes indicate the corresponding spaces for $A^\vee$. The factorization hypothesis gives $D_V=D_K D_Q$ and its dual version. The reflection identity, specialized in `quotient_reflected`, gives
\[
 D_Q(s)=c(s)D'_Q(1-s),\qquad c(s)=\det(-q^{-s}\Phi\mid Q).
\]
`underlyingGamma` uses the ordinary Weil epsilon value $\epsilon_V(s)$ and the inertia-fixed operators. Since the epsilon value for $A$ is $\epsilon_V(s)c(s)$ by `conditionalEpsilonValue`, substitution gives
\[
 \epsilon_V(s)\frac{D_V(s)}{D'_V(1-s)}
 =\epsilon_V(s)c(s)\frac{D_K(s)}{D'_K(1-s)}.
\]
`gammaExpression_eq_underlyingGamma` proves this as equality of punctured germs at every complex center. The common factor $D'_Q(1-s)$ is eventually nonzero there by `spectralReciprocal` and reflection of punctured neighborhoods.

Finally, an isomorphism of the underlying Weil representations gives equal classes in the exact Grothendieck group and conjugates the two inertia actions, including those on the duals. Thus `gammaExpression_eq_of_underlyingEquiv` identifies the ordinary gamma germs without requiring that the isomorphism respect monodromy. Passage from $W_E\times\mathrm{SL}_2(\mathbb C)$ to the pairs and the comparison of modified gamma factors are separate steps.
