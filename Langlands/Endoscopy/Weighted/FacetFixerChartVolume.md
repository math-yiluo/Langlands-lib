# The volume identity of the fixer and the depth-zero lattice in a radical chart

`FixerChartVolumeStatement` compares, in a chart of the dynamic unipotent subgroup, the points of
$U(F)$ fixing a position with the depth-zero lattice of its Lie algebra. It is the comparison of
normalizations that `FixerJacobianStatement` needs beyond the change of variables, the step of
J.-L. Waldspurger, *Endoscopie et changement de caractéristique. Intégrales orbitales
pondérées*, §5.3, p. 1790, where the Haar measures of the unipotent radical and of its Lie
algebra are both normalized by the smooth model of the parahoric. This file states the identity
and does not prove it.

## Data and hypotheses

The data and hypotheses are those of `FixerJacobianStatement` up to the representative of the
dynamic unipotent subgroup: `WaldspurgerGood N (ringChar k)` and
$\operatorname{rank}X^*\le N$; a rational position $v$ of a transport $t$
(`Transport.Position`); a chart $C$ realizing $t$ (`Chart.Realizes`), normalized by a system of
words (`Chart.NormalizedBy`), with rational coordinates $f$; a rational cocharacter $\nu$ of
$G=$ `C.G` in the apartment of $C$ for an integral functional $w$ (`Chart.InApartment`); and a
representative $u\colon U\to G$ of the dynamic unipotent subgroup $U_G(\nu)$. Write
$K_v\subset G(F)$ for the elements fixing $v$ (`Chart.Fixes`), $\mathfrak u$ for
`C.radicalLie ν`, and $\mathfrak g_{v,0}$ for `f.lattice v 0`.

## Assertion

There are elements $y_1,\dots,y_n$ of the coordinate algebra of $U_G(\nu)$, homogeneous of
positive degrees $d_j$ for the grading by $\nu$, such that $\operatorname{aeval}y$ is an
isomorphism from the polynomial algebra in $n$ variables (polynomial coordinates on
$U_G(\nu)$), and such that every additive Haar measure $dN$ on $\mathfrak u$ gives the same mass
to the image of $\{b\in U(F) : u(b)\in K_v\}$ under `RationalDisplacement.radicalChart ν u hu hy`
and to $\mathfrak u\cap\mathfrak g_{v,0}$. Since two Haar measures differ by a positive scalar,
equality for one Haar measure is equality for all.

The radical chart sends $b$ to the vector of $\mathfrak u$ whose linear coordinates attached to
$y$ are the $y$-coordinates of $u(b)$ (see `UnipotentRationalJacobian`).

## Mathematical content

Left translations of $U(F)$ are unipotent triangular in the coordinates $y$, so
$|dy_1\wedge\dots\wedge dy_n|$ is a Haar measure of $U(F)$, and the chart carries it to the Haar
measure of $\mathfrak u$ defined by the same coordinates read linearly at the identity. The
identity therefore says that an invariant top form $\omega$ on $U$ gives
$U(F)\cap K_v$ the same volume as its value $\omega_e$ at the identity gives
$\mathfrak u\cap\mathfrak g_{v,0}$. By Bruhat–Tits theory $U(F)\cap K_v$ is the group of
integral points of a smooth model $\mathcal U$ of $U$ over $\mathcal O_F$ with connected
unipotent special fibre, and $\mathfrak u\cap\mathfrak g_{v,0}$ is the Lie algebra of
$\mathcal U$. For a generator $\omega_0$ of the top forms of $\mathcal U$ over $\mathcal O_F$,
$\mathcal U(\mathcal O_F)$ has $|\omega_0|$-volume $q^{-n}\,\#\mathcal U(k)=1$ and
$\operatorname{Lie}\mathcal U$ has $|\omega_{0,e}|$-volume one, which gives the identity.
