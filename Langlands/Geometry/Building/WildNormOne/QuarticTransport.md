# Transport of the quartic and the norm-one coordinate

Start with a field $F$ of characteristic two containing $\mathbf F_4$,
a unit $t$ and a Galois extension $E/F$ with `IsQuartic F E t v`.
Let $B$ be a local field of characteristic two with uniformizer $s$ and
write $K=B^{\rm nr}$. Suppose a field map $F\to K$ carries $t$ to the
image $a$ of $s^d$ for $d=1$ or $3$.

`QuarticTransportStatement` asks for a finite Galois field extension
$D/K$ and a ring map $j:E\to D$ compatible with $F\to K$, with
`IsQuartic K D a (j v)`. It also asks for an isomorphism from the
base-changed norm-one group scheme of $E/F$ to the norm-one group scheme
of $D/K$. For every rational point over $F$, extending scalars and then
applying the isomorphism gives the coordinate obtained by applying $j$
to its original coordinate. In particular $1+tv$ goes to $1+a j(v)$.

This is the scalar-extension calculation needed in “Fields and point” of
`notes/errata/kaletha-prasad-2023-bruhat-tits-new-approach.md`.
For $d=1$ the reciprocal $u$ of the generator satisfies
$u^4+su^3+s=0$. For $d=3$ the scaled generator $w=sv$ satisfies
$w^4+s^3w+s=0$. Both are Eisenstein over the unramified integers, so the
quartic stays a field. The determinant norm commutes with base change,
which accounts for the isomorphism and compatibility of coordinates.
These two cases let one transport the same point to the two fields used
to measure depth.
