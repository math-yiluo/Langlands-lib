# The two coordinates of the endoscopic label

This is a matrix version of Kaletha, *Covers of reductive groups and
functoriality* (arXiv:2209.14357v2), §3.1, Lemma 3.1.2 and (3.1.2)–(3.1.4),
pp. 45–47. `EndoscopicLabelStatement` concerns the character specifying
the double cover, including its dependence on the adapted pinning.

Let $B\le A$ be subgroups of $\mathrm{GL}_n(\mathbb C)\times W$. Supply
the pinned ambient realization `DualTits.TwistData`, including the simple
Tits lifts and braid relations, the root action and stability on the common
torus. Supply `IsDualGroupData` for $B$ and a pinned group $H$. The matrix
part of the relative section is $m(w)=n(\omega_w)s(w)$, formed with
`TwistData.lift`. Its local constancy is assumed. The cocharacter lattice
of the torus of $H$ carries the action through $q:W\to\operatorname{Aut}_F K$.
For the coroot lattice use an equivariant map $f$ taking a basis $e_i$ to
the simple coroots of $H$, with locally constant action by permutations $\pi$
on this basis. For the simple root subgroups $U_i$ of the dual of $H$,
assume that conjugation by $m(w)$ carries $U_{\pi(w)^{-1}i}(1)$ to $U_i(1)$
or its inverse. This is the unit point condition on the adapted pinning.

The conclusion places $(m(w),w)$ in $B$ and gives a unique hypercocycle
$p=(z,c)$ satisfying `IsEndoscopicLabel`. Its two defining equations are

$$
m(u)m(v)=j(z(u,v))m(uv),\qquad
m(w) U_{\pi(w)^{-1}i}(r)m(w)^{-1}=U_i(c(w)(e_i)\,r).
$$

Membership in `HyperCocycle f` includes local constancy and
$c(u)\,{}^uc(v)=c(uv)\,f^*z(u,v)$. The statement gives $p^2=1$. Thus
`hyperCharacter` on `BarFundamental f` takes values in $\mu_2$. Its pullback
along the dual of the first projection is evaluation at $z$. A normalized
locally constant lift of $c$ to the common torus corrects $m$ to preserve
the simple root parametrizations, with corrected defect in the kernel of
the adjoint map.

Rescaling the simple root parametrizations by signs gives a label of square
one with the same hyperclass. The two characters on the full kernel agree
when restricted to the dual of `HyperClass f` via the dual of the quotient
map. The construction works on $W$ and presupposes the indicated
realizations. It does not construct the quasi-split form, descend a Weil
label to a Galois label, or build the extension of rational points.
