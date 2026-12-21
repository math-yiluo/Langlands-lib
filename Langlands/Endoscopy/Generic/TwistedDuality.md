# Compatible additive lattices for the two Whittaker characters

`TwistedDualityStatement` adapts `Tempered.AdaptedLatticeStatement` to the
moving and fixed spaces in `TwistedFiltrationStatement`. It gives simultaneous
choices of the lattices for `ExponentialCoordinatesStatement`. The scaling
of the moving directions is motivated by the comparison of tests in Varma,
*On descent and the generic packet conjecture*, Remarks 5.25–5.26 and
Lemma 5.28. This formulation concerns only the additive data.

Work over a nonarchimedean local field of characteristic zero with a
unitary additive character $\psi$. Let $X,Y,T$ be finite dimensional
normed spaces with their module topologies, $P=X\times Y$ and
$E=P\times T$. Use symmetric nondegenerate forms $\gamma$ on $P$ and
$\beta$ on $T$. For endomorphisms $d,d'$ respectively, suppose the forms
$\gamma(dm,y)$ and $\beta(d'v,w)$ are skew. Assume the adjoint of the
projection onto $X$ for the first skew form is the projection onto $Y$,
and the adjoint of a continuous projection $q$ for the second skew form
is $1-q$. Here adjoint means the stated bilinear identity even if the
skew form is degenerate. Write $R=\ker d$ and $R'=\ker d'$.

There exist compact open additive subgroups $A,B,Z$ of $X,Y,T$ with the
following properties for every nonzero $t$. Put

$$N=tD((A\times B)\times Z),\qquad D(p,v)=(2p,v),\qquad H=tZ.$$

The product projection $((x,y),v)\mapsto((x,0),qv)$ preserves $N$ and
$q$ preserves $H$. With the annihilator taken for $\psi\circ\beta$,
$d'v\in tZ^\perp$ holds exactly when $v\in H+R'$.

For a point $z\in T$ and biadditive $b'$ on $T$ satisfying
$\beta(z,b'(v,w))=\beta(d'v,w)$, the character
$w\mapsto\psi(\beta(-t^{-2}z,b'(v,w)))$ is trivial on $H$ exactly for
$v\in H+R'$. For a bilinear form $\beta_0$ on $E$ and a biadditive $b$
on $E$, require

$$\beta_0((0,z),b(p,u))=\gamma(dp_1,u_1)+\beta(d'p_2,u_2).$$

Then $u\mapsto\psi(\beta_0(-t^{-2}(0,z),b(p,u)))$ is trivial on $N$
exactly for $p\in N+(R\times R')$. In particular the two tests use the
same $Z$. No division by two inside a prescribed integral lattice is
assumed.
