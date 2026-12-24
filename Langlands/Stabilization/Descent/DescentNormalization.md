# Normalizing a lift of a relative cocycle

`Langlands.Stabilization.Descent.DescentNormalizationStatement` gives the
cochain calculation of Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VII.7.7, pp. 890–891, equations (4)–(7). This is
the first step in recovering a descent class from a triple in the kernel
of $q_0$.

Use two `TwistedElliptic.CoeffComplex` objects $D,E$ concentrated in
degrees $-1,0$. Write $B,T$ for the two terms of $D$, $d:B\to T$ for
its differential, and $p:D\to E$ for the coefficient projection. In the
application $D$ is the geometric adelic complex of
$S_{\rm sc}\xrightarrow{1-\theta}(1-\theta)S$ and $E$ uses the respective
quotients by geometric global points. Thus $\ker p_B$ and $\ker p_T$
model global points. The map $p_B$ is assumed surjective.

`DescentRelative` also specifies an equivariant $j:A\to B$ with $dj=1$,
a stable subgroup $A_0\subseteq A$ mapping to $\ker p_B$, and stable
subgroups $Z\subseteq B$ and $C\subseteq T$. Here $A,A_0$ model adelic
and global geometric points of $\bar S_{\rm sc}$, $j$ is induced by
$\bar\pi_{\star,\rm sc}$, $Z$ represents $Z(I_{\star,\rm sc};\bar F)$
and $C$ the image of $Z(G;\bar F)$ under $1-\theta$. The two geometric
decompositions used in the argument enter as inclusions
$$
 \ker p_T\subseteq C\,d(\ker p_B),\qquad
 \ker p_B\cap d^{-1}(C)\subseteq Z\,j(A_0).
$$

Take a locally constant lift $b$ of the first cochain with
$\partial b(\sigma,\tau)=\sigma(b(\tau))b(\sigma)/b(\sigma\tau)$ in
$A_0$, and continuous total cocycles $k,g$ of $D$ representing the other
two contributions. Write $k_B,k_T$ for the cochain and the element of
$k$, and similarly for $g$. Assume the actions on $D$ are discrete.
Suppose the total cocycle of $E$ with terms
$p_B(j(b)k_Bg_B)$ and $p_T(k_Tg_T)$ has trivial class.

Then there exist $x\in B$, $z\in C$ and a locally constant $b'$ with
$b/b'$ valued in $A_0$ giving the same projected representative, such that
$$
 k_Tg_T/d(x)=z,\qquad
 \delta(\sigma)=x\,\sigma(x)^{-1}j(b'(\sigma))k_B(\sigma)g_B(\sigma)
      \in Z\cap\ker p_B,\qquad
 d(\delta(\sigma))=\sigma(z)/z.
$$
Moreover $\partial b'$ takes values in $A_0\cap j^{-1}(Z)$. This
expresses the constraint on the defect before passing to the simply
connected group modulo its global centre. The geometric identification of
this intersection and the subsequent global lifting theorem are separate
from the cochain argument.
