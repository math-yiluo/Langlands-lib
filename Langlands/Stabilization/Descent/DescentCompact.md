# Transport of the local compact subgroup

`DescentCompactStatement` gives the local calculation outside the
distinguished places in Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2, VII.7.8, pp. 896–898, especially (7).

`DescentCompact` uses a group $G$ acting on $X$ to model twisted
conjugation on geometric points. The maps $j:R\to G$ and $\pi:S\to G$
model the ambient rational points and the rational points of the simply
connected cover of the centralizer of $\eta=\eta_\star$. Write
$K\subset R$ and $O\subset X$ for the subgroup and the twisted set
modelling the hyperspecial data. The argument only uses the specified
group and action properties. Define
$$
 L(a)=\pi^{-1}\bigl(a\,j(K)\,a^{-1}\bigr).
$$

Write $h=h_v[y]$ and $h_\star$ for `star`. Assume $y=ikj(g)$,
$i\eta=\eta$ under the action, and conjugation by $k$ induces an
automorphism $\gamma$ of $R$ preserving $K$. The action of $k$ preserves
$O$ in both directions. Both $j(h)^{-1}y^{-1}\eta$ and
$j(h_\star)^{-1}\eta$ belong to $O$. The input `decompose` is the
consequence of the local conjugacy lemma invoked on p. 897. If
$j(t)^{-1}\eta$ and $j(h_\star)^{-1}\eta$ belong to $O$, then
$t=m h_\star r$ for $r\in K$ with $j(m)$ fixing $\eta$. Assume that
for every such stabilizer element the action of $ij(m)$ by conjugation
lifts along $\pi$ to an automorphism of $S$.

Let $\omega$ on $R$ be invariant under $\gamma$ and trivial on $K$.
The group $A$ models the adjoint points, with designated images
`adI` and `adM` for $i$ and stabilizer elements $m$. Only the values
of `adM` on the stabilizer matter. Assume the character $\omega_H$
of $A$ satisfies $\omega_H(m_{\rm ad})=\omega(m)$ there.

Then there is a single stabilizer element $m$ with
$$
 k j(g)j(h)=j(m)j(h_\star)j(r)k \quad(r\in K)
$$
such that a lift of conjugation by $ij(m)$ carries $L(j(h_\star))$
onto $L(yj(h))$. This is (7) in the transported coordinates.
Moreover $\omega(m)=\omega(ghh_\star^{-1})$, and hence
$$
 \omega_H(i_{\rm ad}m_{\rm ad})^{-1}
 =\omega(h_\star)\omega(h)^{-1}\omega_H(i_{\rm ad})^{-1}\omega(g)^{-1}.
$$
