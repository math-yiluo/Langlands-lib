# The Lie lattice of an integral model is in good position for a cocharacter

`LeviLatticeActualStatement` states, for the actual group schemes of the
Library, the decomposition of the Lie algebra and of its integral lattice that
Waldspurger, *À propos du lemme fondamental pondéré tordu* (2009), §4.4,
p. 146, uses after the change of variables $u\mapsto N$. There the text splits
the condition
$$
 l^{-1}a^{-1}X_{SC}\,a\,l+N\in\mathfrak k_{SC}
 \iff
 l^{-1}a^{-1}X_{SC}\,a\,l\in\mathfrak k_{L_{sc}}\ \text{and}\ N\in\mathfrak k_{SC}\cap\mathfrak u_{Q_L},
$$
for $l^{-1}a^{-1}X_{SC}al$ in the Levi Lie algebra and $N$ in the Lie algebra
of the unipotent radical. This splitting holds because the lattice
$\mathfrak k_{SC}$ is the direct sum of its intersections with the Levi Lie
algebra and with the Lie algebras of the two opposite unipotent radicals. The
abstract consequence, for a lattice in good position, is
`LeviLatticeStatement` (module `Langlands.Endoscopy.Weighted.LeviLattice`);
the statement here provides its hypotheses for the actual objects.

## Statement

Let $F$ be a nonarchimedean local field with ring of integers $\mathcal O_F$
and residue field $k_F$. Let $G$ be a connected reductive group over $F$ (a
`GroupScheme` over `Spec F` with affine total space and affine structure
morphism, satisfying `GroupScheme.IsConnectedReductive`). Let $M$ be an
integral model of $G$ over $\mathcal O_F$ (`GroupScheme.IntegralModel`) whose
special fibre, the base change of `M.group` along $\mathcal O_F\to k_F$, is
connected reductive. Let
$\chi:\mathbb G_{m,\mathcal O_F}\to M$ be a cocharacter of the model and
$\lambda$ = `M.genericCocharacter χ` its generic cocharacter of $G$; the
generic cocharacter of the opposite cocharacter `oppositeCocharacter χ`
($t\mapsto\chi(t^{-1})$) is $\lambda^{-1}$.

Write $\mathfrak g$ = `RationalLie.Space G` for the Lie algebra of $G$ and

- $L=Z_G(\lambda)$ for the centralizer scheme `M.cellLevi χ`, with inclusion
  `M.cellLeviHom χ`, and $e:\mathfrak l\to\mathfrak g$ for its differential
  `GroupScheme.Lie.targetMapLieHom (M.cellLeviHom χ) F`, a Lie algebra map;
- $\mathfrak u$ for the image in $\mathfrak g$ of the Lie algebra of the
  unipotent radical $U_G(\lambda)$, that is the range of the differential
  `GroupScheme.Lie.targetMapLinear` of the inclusion
  `GroupScheme.Dynamic.Affine.unipotentHom (M.genericCocharacter χ)`;
- $\bar{\mathfrak u}$ for the same image for $U_G(\lambda^{-1})$, built from
  `M.genericCocharacter (GroupScheme.Dynamic.oppositeCocharacter χ)`;
- $\mathfrak k$ = `RationalLie.lattice M` for the image in $\mathfrak g$ of the
  integral Lie module of $M$.

The statement assumes that the structure morphisms of `M.cellLevi χ` and of
the two unipotent schemes are affine (instance binders `IsAffineHom`; these
are the hypotheses under which the differentials are defined in the Library).
The conclusion is the conjunction of:

1. $e$ is injective;
2. $e(\mathfrak l)$ and $\mathfrak u+\bar{\mathfrak u}$ are complementary
   subspaces of $\mathfrak g$ (`IsCompl`);
3. $\mathfrak u\cap\bar{\mathfrak u}=0$ (`Disjoint`);
4. every $y\in\mathfrak k$ is $y=a+b+c$ with $a\in\mathfrak k\cap e(\mathfrak l)$,
   $b\in\mathfrak k\cap\mathfrak u$ and $c\in\mathfrak k\cap\bar{\mathfrak u}$.

Together, (2) and (3) say $\mathfrak g=e(\mathfrak l)\oplus\mathfrak u\oplus
\bar{\mathfrak u}$, and (4) says
$\mathfrak k=(\mathfrak k\cap e(\mathfrak l))\oplus(\mathfrak k\cap\mathfrak u)
\oplus(\mathfrak k\cap\bar{\mathfrak u})$.

The subspace $\mathfrak u$ is, by definition, the one called `unipotentLie M χ`
in the statement of the unipotent pushforward
(`Langlands.Endoscopy.Weighted.UnipotentPushforward`), and $e$ is the map
called `leviLie M χ` there; the terms are written out here so that this module
depends only on the dynamic-method and Lie modules it imports.

The statement makes no assumption on the characteristic of $F$, and the
reductivity hypotheses on $G$ and on the special fibre are not needed for the
mathematics below; they are the setting of Waldspurger's §4.4, where $M$ is a
hyperspecial model.

## Mathematical justification

The cocharacter $\lambda$ makes $\mathbb G_m$ act on $\mathfrak g$ through the
adjoint representation, so $\mathfrak g=\bigoplus_{n\in\mathbb Z}\mathfrak g_n$
with $\mathfrak g_n$ the weight-$n$ subspace. By the dynamic method
(Conrad–Gabber–Prasad, *Pseudo-reductive groups*, 2nd ed., Prop. 2.1.8(1),
source `conrad-gabber-prasad-2015-pseudo-reductive`) the closed subgroups
$Z_G(\lambda)$, $U_G(\lambda)$, $U_G(\lambda^{-1})$ have Lie algebras
$\mathfrak g_0$, $\mathfrak g_{>0}=\bigoplus_{n>0}\mathfrak g_n$ and
$\mathfrak g_{<0}=\bigoplus_{n<0}\mathfrak g_n$; the Library theorem
`Langlands.GroupScheme.dynamicLie` (module
`Langlands.GroupScheme.Dynamic.LieProof`) proves this description in terms of
dual-number points. Since the
inclusions are closed immersions their differentials are injective, which
gives (1), and (2), (3) follow from the weight decomposition.

For (4), $\chi$ makes $\mathbb G_{m,\mathcal O_F}$ act on the integral model
$M$ by conjugation, hence on its integral Lie module, the
$\mathcal O_F$-module whose image in $\mathfrak g$ is $\mathfrak k$. A
representation of $\mathbb G_m$ on a module over any ring is a
$\mathbb Z$-graded module (a comodule over $\mathcal O_F[t,t^{-1}]$), so
$\mathfrak k=\bigoplus_n\mathfrak k_n$. The generic fibre of this action is
the action of $\lambda$ on $\mathfrak g$, so $\mathfrak k_n=\mathfrak
k\cap\mathfrak g_n$, and grouping the weights $0$, $>0$ and $<0$ gives the
decomposition $y=a+b+c$.

## Use

Taking for `lat` the additive subgroup with carrier $\mathfrak k$ (the
preimage of the integral Lie module under a linear equivalence), (2)–(4) give
the hypotheses of `LeviLatticeStatement` for $e$, $\mathfrak u$ and
$\bar{\mathfrak u}$ (its first hypothesis follows from (2)), whose conclusion is
Waldspurger's condition (E): for $z\in\mathfrak l$ and $N\in\mathfrak u$,
$e(z)+N\in\mathfrak k$ if and only if $e(z)\in\mathfrak k$ and
$N\in\mathfrak k$.
