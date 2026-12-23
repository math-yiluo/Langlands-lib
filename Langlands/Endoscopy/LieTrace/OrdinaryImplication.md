# The ordinary local implication

`OrdinaryImplicationStatement` uses a characteristic-zero nonarchimedean local field and its algebraic closure. It takes three kernels for the same additive character, on \(G\), its quasi-split inner form \(S\), and the endoscopic group \(H\).

The [geometric hypotheses](OrdinaryGeometry.md) identify the rows in \(\mathfrak h(F)\), the image relation, and the relative Lie transfer factor \(\Delta\) without the fourth term. They also require the kernel analysis and compatibility of the forms and exponential measures through \(S\).

The additional hypothesis is [`OrdinaryComparison`](../LieKernel/Comparison.md). At every row \(Y\) and regular frequency \(Z\) on \(G\), it includes finite orbit presentations and requires
\[
\gamma_G\sum_X\Delta(Y,X)\hat\imath_G(X,Z)
=\gamma_H\sum_{Y'}\sum_W w(W)^{-1}\Delta(W,Z)\hat\imath_H(Y',W).
\]
Here \(X\) runs over rational classes in the fibre of \(Y\), \(Y'\) over rational classes stably conjugate to \(Y\), and \(W\) over rational classes in the reverse fibre of \(Z\). The integer \(w(W)\) counts the rational classes stably conjugate to \(W\).

The conclusion is absolute convergence of the regular orbital integrals on \(G,H\) and [ordinary transfer](Transfer.md). For every source test \(f\) a single target test \(h\) must satisfy
\[
\sum_X\Delta(Y,X)J_G(X,f)=\sum_{Y'}J_H(Y',h)
\]
at every row and for every pair of transversals. In particular, if the fibre is empty the target sum must vanish.

This is the local image question of Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), VIII.7, remark (8), pp. 91–92, with the ordinary kernel identity and normalization of *Le lemme fondamental implique le transfert* (1997), §§1.1–1.3 and 2.2–2.5.
