# The two edge maps on descent parameters

`descentEdges` proves [`DescentEdgesStatement`](DescentEdges.md) in the lifted
coordinates of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VII.6.4. The parameter group and maps occur on pp. 838–839.
The formula for $p'_2$ on p. 840 and equation (2) on p. 841 give the same sign
for the connecting cocycle. Write $D(x)=x\theta(x)^{-1}$. For a lifted cycle
$(t,s)$ the equation $D(t(w))=\sigma_w(s)s^{-1}k(w)$ gives
\[
k(w)=D(t(w))s\sigma_w(s)^{-1}.
\]

## The central cocycle

Two lifts with the same $q$-projection differ by an element whose matrix
commutes with the twist. Faithfulness of $j$ shows that the twist fixes
this element, so the lifts have equal $D$-values. The twist also commutes
with the section $r(w)$, hence $D$ commutes with $\sigma_w$. Applying these
facts to the crossed law for $q\circ t$ gives the crossed law for $D\circ t$.
Multiplication by $s\sigma_w(s)^{-1}$ preserves this law. The other cycle
equation gives
\[
p(D(t(w)))=d(q(t(w)))=p(s)^{-1}p(\sigma_w(s)),
\]
so $p(k(w))=1$ and $j(k(w))$ is central in the dual group.

The assumed continuous factorization $j\circ D=g\circ q$ makes
$j\circ D\circ t$ continuous because $q\circ t$ is continuous. Conjugation
by the continuous section gives continuity of $w\mapsto j(\sigma_w(s))$.
Thus the matrix obstruction $j\circ k$ is continuous even for arbitrary
pointwise lifts. If $(y,w)$ belongs to the L-group, $r(w)^{-1}y$ belongs to
the dual group. Consequently $y$ and $r(w)$ act identically on its centre.
This proves the crossed law for every lift required by `IsCocycle`.

## Passage to the parameter group

By `QuotientGroup.eq`, two lifted cycles $x,y$ have equal parameters exactly
when the projection of $x^{-1}y$ is a total boundary. This says that the
projection of $y$ is the projection of $x$ times that boundary.

Suppose $(t,s)$ projects to the boundary of $b$ and choose $u$ with $q(u)=b$.
The first map gives $\pi(p(s))=\pi(d(b))=1$. The first coordinate of the
boundary gives $D(t(w))=D(u)^{-1}\sigma_w(D(u))$. Substitution yields
$k(w)=z\sigma_w(z)^{-1}$ with $z=sD(u)^{-1}$ and $p(z)=1$. This single
witness works at every place. Both maps therefore descend by
`QuotientGroup.lift`. For any cycle, applying $\pi$ to the displayed
identity for $d(q(t(w)))$ gives the Weil invariance formula for the first map.

## Local comparison

The second map takes values in the quotient of all torus cochains by
`localKernel`. For a central cochain $a$, equality of the classes of $k$
and $a$ means that at each place $i$ there is a $z_i\in\ker p$ with
\[
a(f_i(w))^{-1}k(f_i(w))=z_i\sigma_{f_i(w)}(z_i)^{-1}.
\]
Then $j(z_i)$ witnesses `Cohomologous` from $j\circ a\circ f_i$ to
$j\circ k\circ f_i$ by the same comparison of all lifts. Conversely, the
centre is unchanged by Weil pullback and lies in the image of $j$ by
hypothesis. Lift each local central witness through $j$, evaluate the
relation at $(r(f_i(w)),w)$ and use faithfulness to recover the displayed
equation. The witnesses may vary with $i$. No cocycle condition on $a$
is needed for this equivalence.
