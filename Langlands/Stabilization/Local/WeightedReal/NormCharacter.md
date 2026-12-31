# Affine characters along a geometric norm chart

This is a geometric step toward the compatibility with transfer used in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
V.2.1 (8), printed pp. 496–497. It uses the pinned torus relation of
`SimultaneousTransfer.NormChart` over an algebraically closed field $K$ of
characteristic zero. Its two pins give connected reductive groups $G,H$.
Write $T,T'$ for their maximal tori, $e,e'$ for the twisted origins and
$\xi:T\to T'$ for the chart map. Assume the chart's Weyl compatibility.

Let $u:G(K)\to B$ be a homomorphism to a commutative group, invariant under
source twisted conjugation. There is a unique homomorphism $v:H(K)\to B$
trivial on the points of the derived subgroup and satisfying
$v(\xi(t))=u(t)$ on the pinned tori and
$$
  u(p)=v(\delta)v(e')^{-1}u(e)
$$
for every related pair $(\delta,p)$. The last formula retains the change of
origin for affine characters.

The reason is that source twisted conjugacy leaves $u$ unchanged, so the
norm relation descends its restriction to a Weyl-invariant homomorphism
on $T'(K)$. The Weyl norm maps the intersection of $T'$ with the derived
group into the finite intersection of centre and derived group. The torus
intersection has divisible points over $K$, so a Weyl-invariant homomorphism
is trivial there. This gives descent to the cocentre. The target origin
turns twisted conjugation into ordinary conjugation after its removal.

The assertion concerns group homomorphisms of geometric points. It does
not assert algebraicity, real descent, smoothness, or matching of test
functions.
