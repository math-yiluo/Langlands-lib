# Killing the adjoint cocycle

`Langlands.Stabilization.Descent.descentCentralLift` proves
`DescentCentralLiftStatement`, the centralization argument of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.7.3(1) and the following remark, p. 875, with its use in
VII.7.5, p. 881. The proof uses `descentDoubleClasses`
(`DescentDoubleClassesProof`) and `descentSelection`
(`DescentSelectionProof`).

**The adjoint class is neutral.** Let $z_y$ be the boundary cocycle of
$y\in S$, so that $D.j(z_y(\sigma))=y\sigma(y)^{-1}$. At each place $v$,
the localization criterion of `descentSelection` gives $k\in K_v$ whose
local invariant equals the localization of the class of $z_y$. Since
$q_v\circ i_v=l_v\circ p$ on $I$, restricting the class of $p(z_y)$ along
$\rho_v$ and $l_v$ gives the image under $q_v$ of that localized class,
hence the class of $q_v(z_k)$. This cocycle is trivial because $q_v$
kills every value of $z_k$. The assumed local-global principle for $A$
then shows that the class of $p(z_y)$ is neutral.

**Changing the representative** (`kill_adjoint`). A trivializing cochain
$b\in A$ with $b^{-1}p(z_y(\sigma))\sigma(b)=1$ lifts to $i\in I$ by
surjectivity of $p$. Set $w=D.j(i^{-1})\,y$. Expanding the boundary of
$w$ and applying injectivity of $D.j$ gives

$$
z_w(\sigma)=i^{-1}z_y(\sigma)\,\sigma(i),
$$

so $p(z_w(\sigma))=1$ by equivariance of $p$. The element $w$ lies in
the same double class as $y$, with left factor $i^{-1}$ and right factor
$1$. Since $\ker p=j(Z)$ and $j(Z)$ is central, the values of $z_w$ are
central. Equal double classes have equal invariants by the equality
criterion of `descentDoubleClasses`; the localization criterion of
`descentSelection` then shows that $w$ meets the same local double
classes as $y$, so $w\in S$.

**Equivariance of conjugation** (`central_equivariance`). If every
$z_w(\sigma)$ is central, then $w\sigma(w)^{-1}=D.j(z_w(\sigma))$ commutes
with $D.j(\sigma(t))$ for every $t\in I$. Rearranging
$\sigma(w^{-1}D.j(t)w)=\sigma(w)^{-1}D.j(\sigma(t))\sigma(w)$ gives
$\sigma(w^{-1}D.j(t)w)=w^{-1}D.j(\sigma(t))w$.

**The central lift** (`lift_cocycle`). Choose $f(\sigma)\in Z$ with
$j(f(\sigma))=z_w(\sigma)$. Equivariance and injectivity of $j$ give the
cocycle law for $f$. Composing $f$ with the injective map $D.j\circ j$
gives the boundary $\sigma\mapsto w\sigma(w)^{-1}$, which is locally
constant because the orbit map of $w$ is; hence $f$ is locally constant.

**The image of $H^1(\Gamma,Z)$.** The image of the class of $f$ under
$j$ is the class of $z_w$, which equals the invariant of $y$ because $w$
and $y$ have the same double class. So every invariant of an element of
$S$ lies in the image of the locally constant classes with values in $Z$.
