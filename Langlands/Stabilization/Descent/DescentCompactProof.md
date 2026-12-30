# Transport of the compact subgroup and the local character

`descentCompact` proves `DescentCompactStatement` at one place outside $V$.
The same stabilizer element $m$ gives the transport in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.7.8, (7) on
p. 897 and the local character calculation on pp. 897–898. We use the
notation of [DescentCompact](DescentCompact.md), with $h=h_v[y]$ and
$h_\star=h_{\star,v}$.

## Finding the stabilizer element

The lemma `moved` applies $k$ to the given point of $O$. Since $y=ikj(g)$
and $i^{-1}$ fixes $\eta$, the resulting point is
$$
  k\cdot\bigl(j(h)^{-1}\cdot(y^{-1}\cdot\eta)\bigr)
  = j(\gamma(gh))^{-1}\cdot\eta.
$$
Together with $j(h_\star)^{-1}\cdot\eta\in O$, this permits the use of
`decompose`, the local conjugacy input. It gives $\gamma(gh)=m h_\star r$
with $j(m)$ fixing $\eta$ and $r\in K$. Applying $j$ and multiplying on
the right by $k$ gives
$$
  k j(g)j(h)=j(m)j(h_\star)j(r)k.
$$

## Equality on the cover

Take the automorphism $e$ supplied by `lift` for this $m$. By `mem_level`,
$x\in L(a)$ exactly when $a^{-1}\pi(x)a\in j(K)$. Put
$t=j(h_\star)^{-1}\pi(x)j(h_\star)$. The identity above and the formula
for $\pi(e x)$ give
$$
  (yj(h))^{-1}\pi(e x)(yj(h))=k^{-1}j(r)^{-1}t j(r)k.
$$
The lemma `normalizes` removes the outer conjugation in the membership
test for $j(K)$ by applying $\gamma$ and $\gamma^{-1}$ to preimages in
$K$. Since $j(r)\in j(K)$, the test reduces to $t\in j(K)$. Thus
$e x\in L(yj(h))$ exactly when $x\in L(j(h_\star))$. Writing every
point of the cover as $e x$ gives `levels`, the image equality
$e(L(j(h_\star)))=L(yj(h))$ in the transported coordinates of (7).

## Character values

Apply $\omega$ to the same decomposition of $\gamma(gh)$. Invariance
under $\gamma$ and triviality on $K$ give
$\omega(g)\omega(h)=\omega(m)\omega(h_\star)$, hence
$\omega(m)=\omega(ghh_\star^{-1})$. Since $j(m)$ fixes $\eta$, `agree`
identifies $\omega_H(m_{\rm ad})$ with $\omega(m)$. Taking inverses and
reordering the factors in $\mathbb C^\times$ gives
$$
  \omega_H(i_{\rm ad}m_{\rm ad})^{-1}
  = \omega(h_\star)\omega(h)^{-1}\omega_H(i_{\rm ad})^{-1}\omega(g)^{-1}.
$$
