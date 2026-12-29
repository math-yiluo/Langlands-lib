# Discriminant bounds from the endoscopic expansion

The theorem `endoscopicBound` proves both parts of
[`EndoscopicBoundStatement`](EndoscopicBound.md). For a fixed operator \(U\), the
exponents for the stable families in the expansion give one exponent for all the
endoscopic functions attached to \(U\). The bound itself can depend on the function.

This is the deduction in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, IX.3.4, printed pp. 1023–1025
(`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
`EndoscopicExpansion.expansion` combines the two sums on p. 1024. It supplies the
expansion, bounded coefficients, the root comparison after the change of coordinates
and the stable estimates used on p. 1025. The proof works with these hypotheses
throughout.

## Comparing the weights

Write \(D_F(X)=\prod_{\alpha\in F}\|\alpha(X)\|\) for `rootDiscriminant F X`.
Given `RootsDominated R' R`, set \(R_0=\iota(R')\subseteq R\). Each
\(\beta\in R'\) has the form \(r_\beta\iota(\beta)\) with \(r_\beta\ne 0\).
The injectivity of \(\iota\) on \(R'\) lets `Finset.prod_image` count each image
root once. Taking norms and multiplying gives `rootDiscriminant_dominated`,
\[
  D_{R'}(X)=K D_{R_0}(X),\qquad K=\prod_{\beta\in R'}|r_\beta|>0.
\]

For \(M\le N\), `IsBoundedWithExponent.of_rootsDominated` splits the product over
\(R\) by `Finset.prod_sdiff` and uses \(N=M+(N-M)\) to obtain
\[
  D_R(X)^N = D_{R'}(X)^M w(X),\qquad
  w(X)=\left(\frac{D_{R\setminus R_0}(X)}{K}\right)^M D_R(X)^{N-M}.
\]
Only \(K\) occurs in a denominator, so the identity also holds at zeros of the
root forms. Every root is continuous by finite dimensionality, hence \(w\) is a
continuous nonnegative function. The bounded set \(u\) has compact closure in
\(E\), so `IsCompact.bddAbove_image` gives an upper bound \(B\) for \(w\) there.
If \(\|\psi(X)\|D_{R'}(X)^M\le C\) on \(u\cap\mathrm{reg}\), multiplication by
\(w(X)\) gives the bound \(\max(C,0) B\) for \(\|\psi(X)\|D_R(X)^N\) on the same set.

## Finite sums and uniformity

In `endoscopicTransfer`, apply this comparison to each \(\psi_i\) with \(M=N_i\)
and common exponent \(N\). Write \(C_i\) for the resulting bound and \(T_i\) for
the given bound on \(\|b_i(X)\|\). On \(u\cap\mathrm{reg}\) the expansion and the
triangle inequality give
\[
  \|\varphi(X)\|D_R(X)^N
  \le \sum_i \|b_i(X)\|\,\bigl(\|\psi_i(X)\|D_R(X)^N\bigr)
  \le \sum_i \max(T_i,0) C_i .
\]

For `endoscopicExpansionBound`, fix \(U\). Choose one exponent \(N_i\) for each
whole family \(A_i\) in `S.expansion U`, then take \(N=\sup_{i<n} N_i\) using
`Finset.univ.sup`. This gives zero for an empty sum. Only now choose
\(\varphi\in S.\mathrm{endoscopic}(U)\) and its expansion with \(\psi_i\in A_i\).
`Finset.le_sup` gives all the inequalities \(N_i\le N\) required by
`endoscopicTransfer`, so the same \(N\) works for every such \(\varphi\).
