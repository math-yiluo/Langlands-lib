# Standard partial flags in the even orthogonal group

`Langlands.Endoscopy.EvenOrthogonal.standardFlagStatement` proves
[`StandardFlagStatement`](EvenOrthogonalParabolicStatement.md) over every
field $F$ of characteristic zero for $m\geq 0$ and $d\in F^\times$. The
[flag model](EvenOrthogonalParabolic.md) realizes the standardness
conventions of AGIKMS §§1.2 and A.3 on field points. Write $P^\circ(s)$
for the stabilizer of the selected spaces in SO and $M^\circ(s)$ for the
subgroup that also stabilizes their opposites. If $l$ is the largest
common cut, with default zero, then

$$P^\circ(s)=P^\circ(\operatorname{flip}(s))
\quad\Longleftrightarrow\quad
\text{no wing is specified}\quad\text{or}\quad l=m.$$

## Standardness and conjugation

Let $u_i,v_i$ be the paired hyperbolic basis vectors indexed from $0$ to
$m-1$. Use $U_k,V_k$ for the spans on each side up to but excluding index
$k$. For a root $r^2=d$, put $y_r=(r,1)$ in the binary plane and write

$$W_r=U_m+F y_r,\qquad W^{\mathrm{op}}_r=V_m+F y_{-r}.$$

The spaces $U_k$ are nested by inclusion of their generating sets, all
lie in $W_r$, and a flag chooses at most one $r$. Total isotropy follows
from [`flagStatement`](EvenOrthogonalFlagProof.md). The same theorem gives
preservation of each $W_r$ by the Borel, whose definition already gives
preservation of every $U_k$. Thus $B^\circ\le P^\circ(s)$.

The isometry `exchange` swaps $u_i$ with $v_i$ for every $i$ and fixes the
binary plane. It sends $U_k$ to $V_k$ and $W_{-r}$ to $W^{\mathrm{op}}_r$.
Conjugating by any isometry transports stabilizers to stabilizers of the
image spaces and preserves the determinant. By
[`stabilizes_completion`](EvenOrthogonalFlagProof.md), fixing $U_m$ in SO
suffices to preserve each $W_r$. Transport by `exchange` gives the same
implication for $V_m$ and $W^{\mathrm{op}}_r$. The standard torus lies in
the Borel and preserves every $V_k$, including $V_m$. Hence it lies in
$M^\circ(s)$.

The reflection $\epsilon$ preserves $U_k$ and sends $W_r$ to $W_{-r}$ by
`flagStatement`. It commutes with `exchange`, giving the corresponding
formulas for the opposite flag. Applying stabilizer transport at every
step gives both conjugation equalities for `flip`.

## Redundancy and distinctness

If $l=m$, stabilization at the selected cuts includes stabilization of
$U_m$ and, for the Levi, $V_m$. Indeed a nonempty finite set contains its
maximum. For empty cuts the hypothesis forces $m=0$, and these spaces are
zero. The two completion implications now show that `eraseWing` preserves
both groups. The two flags obtained by erasing before or after a flip are
identical. Without a wing the flip itself leaves the flag unchanged.

Suppose instead that a wing $r$ is specified and $l<m$. Take $i=l$,
$u=u_i$, $v=v_i$ and $y=y_r$. For the symmetric pairing $B$ consider

$$a(z)=z+B(z,v)y-B(z,y)v.$$

The vectors $v,y$ are isotropic and mutually orthogonal. In the expansion
of $B(a(z),a(w))$ the terms pairing two corrections vanish and the terms
with one correction cancel by symmetry. By
[`form_nondegenerate`](EvenOrthogonalGeometry.md) and finite dimensionality
this gives an isometry. Its square $g=a^2$ belongs to SO since
[`det_eq_one_or_neg_one`](EvenOrthogonalComponentProof.md) gives
$\det a\in\{1,-1\}$.

Each selected $U_k$ has $k\le i$, so $B(z,v)=0$ there by induction on
the span. Also $B(z,y)=0$ throughout $W_r$ by total isotropy. Thus $a$
fixes each selected $U_k$ pointwise and preserves $W_r$, so $g\in P^\circ(s)$.
But $a(u)=u+y$ and $a(y)=y$, whence $g(u)=u+2y$. If $g$ stabilized
$W_{-r}$, then $u\in W_{-r}$ would imply $2y\in W_{-r}$ and hence
$y\in W_{-r}$. This would give $W_r\subseteq W_{-r}$. Both spaces have
dimension $m+1$, contradicting their distinctness in `flagStatement`.
This exhibits an element of $P^\circ(s)$ outside the flipped stabilizer.
