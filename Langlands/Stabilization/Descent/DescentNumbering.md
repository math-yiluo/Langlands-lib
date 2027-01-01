# Ordered Cartan matrices of a nonconstant component

`DescentNumberingStatement` concerns a triple $T$ with first pinned group
$G$ and second pinned group $B$ over any field. Choose a simple root $i$
of $B$ and any profile $k$ of its component with positive cost. The
statement gives a positive rational $a$ and a numbering of that same
component as in `DescentGeometry.Numbered T i a k`.

For a numbering $e$ of the second simple roots in the component, use
$\tau e$ on the first side. In `HasNumbering` the matrix $M$ records
the pairing of a **root in the row** with a **coroot in the column** on
the first side. The second matrix is $M^t$. With indices starting at zero,
the scales $b(e(x))$ are specified as follows.

| Profile | $M$ in `CartanMatrix` | Indices of scale $a$ | Scale elsewhere |
| --- | --- | --- | --- |
| `BC n` | $B_n$ | $0,\ldots,n-2$ | $2a$ |
| `CB n` | $C_n$ | $n-1$ | $2a$ |
| `F4` | $F_4$ | $0,1$ | $2a$ |
| `G2` | $G_2$ | $0$ | $3a$ |

Both classical rows require $n\ge 2$. For $n=2$ either name is allowed
and the numbering reverses between the two rows. The identity row is
excluded by positive cost.

This is a derived form of the elementary list in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, III.6.1,
pp. 375–376, (2)–(5). We follow `NonstandardBound` on the repeated group
label in (3). The map $j_*$ takes the first coroot to $b$ times its
second counterpart. Thus $b_x M_{xy}=b_y C_B(x,y)$ by the root and
coroot equations, as in `NonstandardDiagramWeightsStatement`. The finite
Cartan classification leaves a multiple edge for a nonconstant scale,
and the ratio across it forces the two orientations to be opposite.
The profile counts distinguish the resulting numberings up to the
rank-two choice. This statement retains the common factor $a$ for
comparison with the geometric orbit lengths. It assumes the given
profile and does not assert its existence.
