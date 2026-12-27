# Comparing split coroots through their opposite root subgroups

[ArchimedeanCompactGrades](ArchimedeanCompactGrades.md) compares the rank-one factors in the split case of AGIKMS v3, Theorem 1.8.1, using the reduction in §§2.1–2.3 and §2.6 and the normalization in §1.7. The compact diagonal comparison needed there follows from a calculation in $\mathrm{SL}_2$. This module proves that calculation for two homomorphisms $\varphi,\psi$ to a common group $G$. Their fields $F,K$ are real or complex in the sense of `RCLike`. Write $U,L$ for the upper and lower elementary matrices, $D(a)=\operatorname{diag}(a,a^{-1})$ and $w=U(1)L(-1)U(1)$.

`OppositeImages` requires a real linear equivalence $f:F\to K$ matching the two upper parametrizations, inclusion of the lower image of $\varphi$ in that of $\psi$, and injectivity of $\psi$ on $U$. When $G$ has a topology and both upper parametrizations are embeddings, `of_ranges` constructs this data from equality of the upper ranges and the lower inclusion. The change of parameter is additive by multiplication in $U$ and continuous by the embedding property. Its real linearity follows by continuity. In particular `same_dimension` excludes a real chart paired with a complex one.

The main issue is that the homomorphisms can have a kernel. If $\psi(U(x))=\psi(L(y))$, take fourth powers and conjugate by the image of $D(2)$. This identifies $\psi(U(16x))$ with $\psi(L(y))$, so $16x=x$ and $x=0$. Now suppose $\psi(g)$ conjugates a nontrivial upper element to a lower element. If $g_{11}\ne 0$ in one-based indices, left multiplication by $L(-g_{21}/g_{11})$ makes $g$ upper triangular without changing the conjugated element. This would identify a nonzero upper parameter with a lower one, a contradiction.

By the opposite factorizations in `Langlands.GroupScheme.SplitExistence.OppositeFactorPairs`,
\[
 D(a)w = U(a)L(-a^{-1})U(a)=L(-a^{-1})U(a)L(-a^{-1}).
\]
Thus $D(a)w$ conjugates $U(a)$ to $L(-a^{-1})$. Write $\varphi(L(-a^{-1}))=\psi(L(y))$. The upper left entry of $U(f(a))L(y)U(f(a))$ must vanish, giving $1+f(a)y=0$. It follows that `weyl` identifies $\varphi(D(a)w)$ with $\psi(D(f(a))w)$. Dividing by the identity at $a=1$ gives `diagonal`,
\[
 \varphi(D(a))=\psi(D(f(a)/f(1))).
\]
In particular the images agree at $-1$. Conjugating $U(1)$ by $D(a)$ gives $(f(a)/f(1))^2 f(1)=f(a^2)$ by `square`. For complex charts this forces $f(i)/f(1)=\pm i$. By real linearity $f(z)/f(1)$ is then either $z$ for all $z$ or $\bar z$ for all $z$. The latter is $z^{-1}$ on the unit circle. The theorem `circle` gives the corresponding alternatives on the diagonal images. The comparison leaves the geometry of the root images as a hypothesis.
