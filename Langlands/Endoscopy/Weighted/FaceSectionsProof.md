# Face sections for centralizer descent: proof

The module `Langlands.Endoscopy.Weighted.FaceSectionsProof` proves
`FaceSectionsStatement` of `Langlands.Endoscopy.Weighted.FaceDescent` as the
theorem `faceSections`. This is the first half of `FaceDescentStatement`, the
pointwise formula behind Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.1.5, pp. 194–195; see `FaceDescent.md` for the
conventions and sources. The proof uses only Library results and no unproved
statement.

Notation: $R',b$ are the twisted roots and Levi space, $R,a$ the centralizer
roots and Levi space with $b\subseteq a$. A subscript denotes Levi roots, so
$R'_Q=\operatorname{leviRoots}(R',Q)$. For a face $Q$ of $R'$ in $b$ with
representing point $x_Q\in b$, put $B=\operatorname{posSet}(R,x_Q)$ and
$z_Q=\operatorname{centralSpace}(R'_Q)$.

## Center inclusion

`centralSpace_leviRoots_le_of_compatible`: assume every nonzero restriction
$\alpha_b$ of a root $\alpha\in R$ to $b$ equals $r\,\beta_b$ for some
$\beta\in R'$ and $r\in\mathbb R$. Then for $x\in b$,

$$
\operatorname{centralSpace}(R'_{\operatorname{posSet}(R',x)})\subseteq
\operatorname{centralSpace}(R_{\operatorname{posSet}(R,x)}).
$$

Let $y$ be in the left side. The root system $R'_{\operatorname{posSet}(R',x)}$
has Levi space $b$ (`isLeviSpace_leviRoots_of_mem_faces`), so its center lies
in $b$ (`centralSpace_le_of_isLeviSpace`) and $y\in b$. A root of
$R_{\operatorname{posSet}(R,x)}$ is a root $\alpha\in R$ with
$\langle\alpha,x\rangle=0$ (`mem_leviRoots_posSet`). As $x,y\in b$, the inner
products of $\alpha$ with $x$ and $y$ equal those of $\alpha_b$
(`inner_restrictedRoot`). If $\alpha_b=0$, then $\langle\alpha,y\rangle=0$.
Otherwise $\alpha_b=r\beta_b$ with $r\ne0$, so
$0=\langle\alpha,x\rangle=r\langle\beta,x\rangle$ gives
$\langle\beta,x\rangle=0$. Thus $\beta$ is a root of
$R'_{\operatorname{posSet}(R',x)}$, so $\langle\beta,y\rangle=0$ and
$\langle\alpha,y\rangle=r\langle\beta,y\rangle=0$.

## Existence

`nonempty_faceSections`: under the same compatibility, `FaceSections R' R b a`
is nonempty. For each face $Q$ choose, by `mem_faces_iff`, a point $x_Q\in b$
with $\operatorname{posSet}(R',x_Q)=Q$, and put $x_Q=0$ for other $Q$. The
center inclusion at $x_Q$ gives the field `centers`. For the offset take any
transverse offset for $R_B$, $b$ and $a$; one exists by
`WeightProjection.exists_transverseOffset`, which needs only $b\le a$.

## Selected faces

`FaceSections.selected_mem_faces`: for every datum $D$, every face $Q$ and
every $L$ in the support at $Q$, the set $T(Q,L)$ (`D.selected Q L`) is a face
of $R$ in $a$ with space $L$. Membership in the support means that $L$ is a
Levi space of $R_B$ in $a$ with $d(b,z_Q,a,L)\ne0$. The set $B$ is a face of
$R$ in $a$, since $x_Q\in b\subseteq a$. Hence $R_B$ is a root set
(`isRootSet_leviRoots`) with Levi space $a$. Also $z_Q\subseteq b$, because
$R'_Q$ has Levi space $b$, and $z_Q\subseteq\operatorname{centralSpace}(R_B)$
by `centers`. So `faceSpace_descentSection` shows that the descent section $T$
of $R_B$ at the offset is a face of $R_B$ in $a$ with space $L$. Then
$T(Q,L)=B\cup T$ is a face of $R$ in $a$ by `HeightBlock.union_mem_faces`,
which perturbs $x_Q$ in the direction of a point defining $T$, and
$\operatorname{faceSpace}(R,a,B\cup T)=\operatorname{faceSpace}(R_B,a,T)=L$
by `HeightBlock.faceSpace_union`.

`faceSections` combines the existence and the selected faces into
`FaceSectionsStatement`.
