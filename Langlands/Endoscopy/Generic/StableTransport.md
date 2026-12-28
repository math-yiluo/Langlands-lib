# Descending a geometric conjugation on a Cartan

Let $F$ be a nonarchimedean local field of characteristic zero, $K/F$
a Galois extension and $P$ a kernel for $G$ satisfying `P.IsKernel`.
Fix a regular Lie algebra point $x$ over $F$ and a vector
$v\in\mathfrak g_x$ regular in the ambient Lie algebra. Write $u_K$ for
the scalar extension of a vector $u$.

`StableTransportStatement` gives two properties of $g\in G(K)$.

* If $h\in G(K)$ acts on $v_K$ in the same way as $g$, then the two
  adjoint actions agree on every $u_K$ for $u\in\mathfrak g_x$.
* Let $y$ be regular over $F$ and $w\in\mathfrak g_y$ ambient regular.
  If $\operatorname{Ad}(g)v_K=w_K$, there is an $F$-linear isomorphism
  $e\colon\mathfrak g_x\to\mathfrak g_y$ with $e(v)=w$ and
  $e(u)_K=\operatorname{Ad}(g)u_K$ for every $u$. It carries `P.dZ x`
  to `P.dZ y`.

The assertion concerns the restriction of the adjoint action to the
Cartan. The element $g$ may be defined only over $K$. This consequence
of regular centralizer geometry and invariant pairing extension supplies
the stable change of Cartan for the ordinary Lie transfer argument in
AGIKMS, Appendix D.3, pp. 183–185.
