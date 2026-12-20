# Endoscopic data in the matrix model of the L-group

This module defines endoscopic data, their equivalences, the automorphism
group `Aut(G')`, the outer automorphism group `Out(G')` and ellipticity, for
ordinary and twisted endoscopy at once, on the dual side.

Sources:

- C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces
  tordue*, vol. 1, Progress in Mathematics 316, 2016, I.1.4–I.1.5 (I.1.5 on
  pp. 8–9).
- R. Kottwitz and D. Shelstad, *Foundations of twisted endoscopy*,
  Astérisque 255, 1999, §2.1, pp. 17–20, definitions (2.1.1)–(2.1.8).
- R. P. Langlands and D. Shelstad, *On the definition of transfer factors*,
  Math. Ann. 278 (1987), 219–271, §1.2.

## The L-group and the twist

The L-group `ᴸG = Ĝ ⋊ W` is given by a
`Langlands.Endoscopy.Generic.MatrixLGroup W`: a subgroup of
$\mathrm{GL}_n(\mathbb C)\times W$ over the second projection whose kernel
`MatrixLGroup.dual` is the dual group $\hat G$. A `TwistedMatrixLGroup W`
adds a matrix `twist` such that conjugation by `(twist, 1)` preserves the
L-group. It realizes the dual automorphism $\hat\theta$ of
Mœglin–Waldspurger I.1.4 inside a matrix model of
$\hat G\rtimes\langle\hat\theta\rangle\rtimes W$; the twisted dual space
$\hat G\hat\theta$ is the coset $\hat G\cdot$`twist`, and for
$\tilde s\in\hat G\hat\theta$ the automorphism $\mathrm{ad}_{\tilde s}$ of
`ᴸG` is conjugation by `(s̃, 1)`. `MatrixLGroup.untwisted` is the case
`twist = 1`.

`center L` is $Z(\hat G)$, the elements of $\hat G$ commuting with $\hat G$.
For `x = (g, w)` in the L-group and $z\in Z(\hat G)$ the action of $w$ on $z$
is $g z g^{-1}$; it depends only on $w$ because $z$ is central. With this
action, `IsCocycle L a` says that `a : W → Z(Ĝ)` is a continuous 1-cocycle,
and `Cohomologous L a a'` says that $a'(w)=a(w)\,z\,w(z)^{-1}$ for some
$z\in Z(\hat G)$.

## Endoscopic data

Fix a cocycle `a` representing the class $\mathbf a\in H^1(W_F,Z(\hat G))$ of
Mœglin–Waldspurger I.1.5 (Kottwitz–Shelstad's $\mathbf a$, from which the
character $\omega$ of $G(F)$ is obtained). An `EndoscopicDatum L a` is the
dual part of a triple $(G',\mathcal G',\tilde s)$ of Mœglin–Waldspurger
I.1.5, equivalently of a tuple $(H,\mathcal H,s,\xi)$ of Kottwitz–Shelstad
(2.1.1)–(2.1.4) with $\mathcal H$ identified with its image under $\xi$, as
Kottwitz–Shelstad do after (2.1.6):

- `group` is $\mathcal G'$, a subgroup of `ᴸG` (`le`), closed in `ᴸG`
  (`isClosed`, in the subspace topology of the L-group);
- `s` is $\tilde s$, an element of $\hat G\hat\theta$ (`s_mem`) which is
  semisimple (`semisimple`: its matrix is diagonalizable);
- `dual_eq`: $\mathcal G'\cap\hat G=\hat G_{\tilde s}$, the identity component
  of the centralizer of $\tilde s$ in $\hat G$; the identity component is
  taken in the topology of $\mathrm{GL}_n(\mathbb C)$, which for complex
  algebraic groups is the Zariski identity component;
- `split`: $\mathcal G'\to W$ has a continuous homomorphic section, so
  $1\to\hat G_{\tilde s}\to\mathcal G'\to W\to 1$ is exact and split;
- `cocycle`, `isCocycle`, `cohomologous`, `conj`: there is a continuous
  cocycle $a':W\to Z(\hat G)$ in the class of `a` with
  $\mathrm{ad}_{\tilde s}(g,w)=(a'(w)g,w)$ for $(g,w)\in\mathcal G'$.

The quasi-split group $G'$ is not a field. In the sources it is required to
have $\hat G_{\tilde s}$, with the action of $W$ defined by $\mathcal G'$, as
dual group; by the classification of quasi-split groups this determines $G'$
up to $F$-isomorphism. The structure records the local condition on the
cocycle (cohomologous to `a`); the global condition of Kottwitz–Shelstad
(everywhere locally equivalent) is not formalized here.

`StandardEndoscopicDatum L` is the case `twist = 1`, `a = 1`: the standard
endoscopic data of Kottwitz–Shelstad §2.1, i.e. the data of
Langlands–Shelstad §1.2 with $\mathcal H$ embedded in `ᴸG` by $\xi$. Here
$\tilde s=s\in\hat G$ is semisimple, $\xi(\hat H)$ is the identity component
of $\mathrm{Cent}(s,\hat G)$ and $\mathrm{Int}(s)\circ\xi=a'\cdot\xi$ with $a'$
a coboundary.

## Equivalences, automorphisms and Out

`IsEquivalence D₁ D₂ x` is the definition of Mœglin–Waldspurger I.1.5 and of
Kottwitz–Shelstad (2.1.5)–(2.1.6): $x\in\hat G$,
$x\mathcal G'_1x^{-1}=\mathcal G'_2$ and
$x\tilde s_1x^{-1}\in Z(\hat G)\tilde s_2$. `Equivalent` asks for some such
$x$. For standard data Langlands–Shelstad §1.2 use the weaker condition
$x s_1x^{-1}\in Z(\hat G)Z(\xi_2)^\circ s_2$, where $Z(\xi_2)$ is the
centralizer in $\hat G$ of $\xi_2(\mathcal H_2)$; for elliptic data
$Z(\xi_2)^\circ\subseteq Z(\hat G)$ and the two conditions agree. This module
follows Mœglin–Waldspurger and Kottwitz–Shelstad.

`aut D` is the group $\mathrm{Aut}(G')$ of self-equivalences, a subgroup of
$\hat G$; the subgroup proofs are the direct computations
$xy\tilde s(xy)^{-1}=(z_yz_x)\tilde s$ and $x^{-1}\tilde sx=z_x^{-1}\tilde s$,
using that $z_x,z_y$ commute with $\hat G$. `conj_mem_dual` shows that
elements of `aut D` normalize $\hat G'$ (`dual D`, the group
$\mathcal G'\cap\hat G$).

An automorphism $x$ determines the $F$-automorphism $\alpha_x$ of $G'$ dual to
$\mathrm{ad}_x^{-1}$ on $\hat G'$, well defined modulo inner automorphisms, and
Mœglin–Waldspurger define $\mathrm{Out}(G')$ as the group of the classes
$\alpha_x$ in the outer automorphism group of $G'$ (Kottwitz–Shelstad: the
image of (2.1.8)). The class of $\alpha_x$ is trivial exactly when
$\mathrm{ad}_x$ induces the identity on the based root datum of $\hat G'$, that
is, when $\mathrm{ad}_x$ restricted to $\hat G'$ is an inner automorphism of
$\hat G'$. Accordingly `outKernel D` is the subgroup of $x\in$ `aut D` for
which there is $h\in\hat G'$ with $xyx^{-1}=hyh^{-1}$ for all $y\in\hat G'$.
The instance `outKernel_normal` shows that it is normal in `aut D`, and
`Out D` is the quotient group. By the first isomorphism theorem `Out D` is the
image of $x\mapsto\alpha_x$. Kottwitz–Shelstad (p. 19) and
Mœglin–Waldspurger give the exact sequence
$1\to(Z(\hat G)/(Z(\hat G)\cap\hat G'))^{\Gamma}\to\mathrm{Aut}(G')/\hat G'
\to\mathrm{Out}(G')\to1$; in standard endoscopy $Z(\hat G)\subseteq\hat G'$, so
`Out D` is $\mathrm{Aut}(G')/\hat G'$. This module states neither fact.

`IsElliptic D` is the definition of Kottwitz–Shelstad §2.1:
$\xi(Z(\hat H)^\Gamma)^\circ\subseteq Z(\hat G)$. Here $Z(\hat H)^\Gamma$ is the
set of $h\in\hat G'$ with $(h,1)$ commuting with all of $\mathcal G'$: such $h$
is central in $\hat G'$, and on $Z(\hat G')$ the action of $w\in W$ defined by
$\mathcal G'$ is conjugation by any element of $\mathcal G'$ over $w$.

## Scope

The matrix model does not by itself say that $\hat G$ is an algebraic,
reductive subgroup of $\mathrm{GL}_n(\mathbb C)$; the definitions here do not
need it, and results about these objects state it as a hypothesis. The
module does not construct the dual group of a given reductive group over $F$
or attach the group $G'$ to a datum.
