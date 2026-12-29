# Truncation and overlap for the adjoint action

This module formulates two geometric estimates and a conditional extension
principle. These are internal statements motivated by the problem of excluding
a distribution supported on the singular locus. The module does not prove any
of the three statements.

Write $G$ for the rational points of an affine connected reductive group of
finite type over a nonarchimedean local field $F$ of characteristic zero,
$V$ for its rational Lie algebra, and $gz$ for the adjoint action.
Regularity means `Regular` in `LieKernel.Comparison`. A scale $a$ is a
nonzero element of $F$ such that $a^n$ tends to zero.

## Truncation near a regular point

`CartanTruncationStatement` fixes a regular $x$ and Haar measure $dt$ on
$T=G_x$. There is a neighborhood $U$ of $x$ with the following property.
For each scale $a$ and compact $B\subset V$, there are a compact open subgroup
$K\subset G$, a real $A>0$ and a natural number $d$. For every natural $n$,
compact $C\subset G$ and real $\epsilon>0$, one can find a compact open set
$D\subset G$, a real $m>0$ and a finite set $S\subset G$ satisfying

$$
\begin{aligned}
\left|dt\{t\in T:btc\in D\}-m\right| &\leq \epsilon m
    &&(b,c\in C),\\
\#S &\leq A(n+1)^d m,\\
\{g\in D:\exists y\in U,\ a^n(g^{-1}y)\in B\}
    &\subseteq \bigcup_{r\in S} KrK .
\end{aligned}
$$

The same $m$ normalizes both the torus fibers and the count. This formulation
is designed for integration on $T\backslash G$ even when $T$ is noncompact.
The intended geometric approach is to truncate by a height ball whose torus
volume changes little under bounded shifts, and use Cartan decomposition to
count the double cosets meeting the indicated set.

## Overlap near the singular locus

`AdjointOverlapStatement` fixes Haar measures $dg$ on $G$ and $dz$ on $V$,
and a scale $a$. It asks for clopen sets $E_n\subset V$ containing all
nonregular points and a neighborhood $M$ of zero. Almost every $z$ for $dz$
is eventually outside $E_n$, and membership in $E_n$ is unchanged by
translation by $a^nv$ for every $v\in M$. For every compact $B\subset V$
and compact open subgroup $K\subset G$ there are real $A>0$ and $0<\rho<1$
such that for every $n$ and every $g\in G$,

$$
dg(KgK)\,dz\{z\in B\cap E_n:gz\in B\}\leq A\rho^n.
$$

The intended choice of $E_n$ thickens the singular locus by a shrinking
lattice. The product of measures is motivated by comparing a lattice
intersection with an intersection of compact open subgroups. A polynomial
sublevel bound along regular directions in the overlap could then give the
geometric decay.

## Extension principle

`OrbitalTruncationReductionStatement` asserts that these two statements and
`LieTrace.OrbitalHoweStatement` imply `OrbitDensityExtensionStatement`, all
in the same universe. Thus for the kernel data and coherent measures of
`OrbitDensityReduction`, the identity

$$
J(x,\widehat f)=\int_V f(z)\theta(z)\,dz
$$

for all Schwartz–Bruhat functions supported on the regular locus extends to
all Schwartz–Bruhat functions, for a regular $x$ and any locally integrable
$\theta$. Here the additive Haar measure is the kernel's self-dual measure.

The motivation is to cut $f$ down to $f_n=1_{E_n}f$. Dominated convergence
handles the density integral for $f_n$. The Fourier transforms have a common
open group of additive periods because the supports of the $f_n$ lie in one
compact set. Howe finiteness suggests averaging their orbital integrals on
one small neighborhood of $x$. After truncating the group integral, Fourier
inversion of the averaging operation leads to the overlaps above. The two
bounds are chosen so that the resulting estimate after division by $m$ is a
polynomial in $n$ times a geometrically decreasing factor.
