# From an unramified global datum to covering coordinates

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VII.6.4, printed pp. 839–841 (membership in $P(H)$) and pp. 842–843
(the fixed-point comparison in (4)).

`DescentForwardStatement` computes the matrix cocycle of a presented global
datum from its cochain by the formula of (2) on p. 841,

$$a'(w)=j(t(w)\theta(t(w))^{-1}s\,\sigma_w(s)^{-1}).$$

If $(1,f(w))$ belongs to the subgroup for every inertia element, it also
supplies $a$ in the covering torus and a pointwise cochain $v$ with

$$v(w)\tau(v(w))^{-1}=\rho_w(a)a^{-1},\quad
p(k(a))=p(s),\quad q(k(v(w)))=q(t(f(w))).$$

These are the coordinates of the local image criterion in `DescentRestriction`.

The argument uses another route to the forward comparison on p. 841.
`InertiaDiagram.Covers` requires that the covering torus embed in the cover
and be the full inverse image of the ambient torus there. For a lift $a$ of
$s$ modulo the centre it also requires that each element of the neutral
centralizer lift to a fixed point of $\operatorname{Ad}(j_{sc}(a))\theta_{sc}$
up to a factor in the connected fixed torus. This is the part of the covering
comparison on p. 843 used here, allowing that torus factor. The assertion
uses these as geometric inputs. It makes no claim of a continuous choice of
$v$ or of a cocycle law for the original full-torus cochain $t$.
