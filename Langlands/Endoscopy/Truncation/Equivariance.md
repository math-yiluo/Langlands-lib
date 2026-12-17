# Arthur truncation and twisted pullback

`EquivarianceStatement` compares two operators on actual rationally invariant functions. Let $G$ be affine connected reductive and locally of finite type over a number field $F$. Take a maximal split torus with monomorphic inclusion $i$, generic cocharacter $\nu$, relative reflection data $D$, an Iwasawa compact $K$ for the minimal parabolic and bijective `restrictToTorus` there. Use $A=G(\mathbb A_F)$ and $\Gamma$ the rational image in $A$.

Write $b=\theta^{-1}$ for the map of arguments induced by an $F$-automorphism $e$. `Compatible` asks for an integral linear permutation $\sigma$ of the character lattice preserving the set $\Delta$ of simple relative roots, and a real linear equivalence $w$ of the real cocharacter space. For every $J\subseteq\Delta$, $e$ must match the standard parabolics and radicals at $J$ and $\sigma J$ as in `MatchesPair`. The other two requirements are
$$
H_0(bx)=wH_0(x),\qquad
\widehat\tau_{\sigma J}^{G}(wv)=\widehat\tau_J^{G}(v).
$$

Under these geometric hypotheses `Equivariant` asserts that $b^{-1}$ preserves $\Gamma$ in both directions and gives the following comparison. The identity maps are included separately. Let $\omega:A\to S^1$ be a continuous character trivial on $\Gamma$ and every standard adelic radical. Let $\varphi\in\texttt{RationalPullback.Functions}\,\Gamma$ be measurable and bounded on compact sets. For any rational lift $d$, $a,x\in A$, and parameter $p$, put
$$
U\varphi(x)=\omega(b(xa))\varphi(b(xa)),\qquad R_{ba}\varphi(y)=\varphi(y\,b(a)).
$$
The left side below uses `RationalPullback.action` for $\theta,d,a,\omega$. Its evaluation above follows from `action_apply`. Then
$$
\Lambda^p(U\varphi)(x)=\omega(b(xa))\,(\Lambda^{wp} R_{ba}\varphi)(b x).
$$
For $a\in K$ this gives $\Lambda^p(U\varphi)=U(\Lambda^{wp}\varphi)$ and hence commutation if $wp=p$. In particular one can take $a=1$. The compactness condition on the translating element here is membership in the chosen $K$. Arbitrary right translation can affect the height in the cutoff.

`ConvergesAt` asserts integrability of the normalized constant terms at all arguments and finiteness of the support of each coset cutoff at the displayed evaluation point. This is included for every truncation in the formulas. The parameters are unrestricted for this pointwise result on the full adelic group.

The formula is derived from Arthur, *An introduction to the trace formula*, §13, p. 68, (13.1), and Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. II, X.5.1, p. 1204. Apply `PairTransportStatement` to each term, reindex the rational cosets and then the subsets of $\Delta$. Their cardinalities and hence their signs are unchanged. The cutoff transforms by $w(H_0(y)-p)=H_0(by)-wp$. When $a\in K$, $H_0(ya)=H_0(y)$ also allows direct evaluation at $b(xa)$. The finiteness input is `ArthurTruncation.truncationFiniteness`, corresponding to Arthur, *A trace formula for reductive groups I*, §5, pp. 936–937, Lemma 5.1. This comparison concerns the truncation expansion alone and makes no assertion about convergence of a trace integral.
