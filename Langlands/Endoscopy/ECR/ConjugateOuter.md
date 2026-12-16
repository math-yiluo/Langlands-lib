# Conjugate contragredient and the two outer factors

In Appendix C.2, p. 169 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, a fixed Jacquet constituent has outer factors $\tau$ and ${}^c\tau^\vee$. Here the coefficient automorphism $\sigma$ realizes $c$, possibly the identity. Write $\theta_d$ for the pinned twist of §1.4 on $\mathrm{GL}_d(E)$.

For an irreducible admissible $\tau$ of positive rank over a nonarchimedean local field, `pinnedDualEquiv` constructs
$$
\tau\circ\theta_d\ \simeq\ \tau^\vee\circ\sigma,
$$
where $\sigma$ acts entrywise on the group and $\tau^\vee$ is the smooth contragredient. The action of $J^{-1}$ removes the conjugation by the signed antidiagonal $J$. The equivalence of inverse transpose with the smooth contragredient is `Langlands.LocalField.gelfandKazhdanContragredient`, applied to the matrix after entrywise $\sigma$.

Given any such equivalence $e$, `outerEquiv` acts as $1\otimes e$. It carries the two-copy flip to the involution `dualFlip` on $\tau\boxtimes({}^c\tau^\vee)$. Its value on $v\otimes w$ is $e^{-1}w\otimes ev$.

When $\sigma$ is continuous, `dualFlip_independent` shows that the operator is independent of $e$. Indeed the pinned pullback is again irreducible admissible. For another identification $f$, Schur's lemma gives $e^{-1}f=c\,1$. Thus $e^{-1}w=c f^{-1}w$ and $fv=c ev$. Moving the scalar across the tensor product gives the same flip on pure tensors and hence on the entire space.
