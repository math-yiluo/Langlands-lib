# Kottwitz's automorphisms of an endoscopic datum

Kottwitz defines endoscopic data, their isomorphisms and the number
$\lambda$ on the dual side, but not in the form of Kottwitz–Shelstad and
Mœglin–Waldspurger that `Langlands.Endoscopy.Data.Basic` uses. This module
writes Kottwitz's conditions on an automorphism for a standard endoscopic
datum of the matrix model. It states that for elliptic data these conditions
cut out the group `EndoscopicDatum.aut`.
It builds on `Langlands.Endoscopy.Data.Basic` (`EndoscopicDatum`, `dual`,
`aut`, `IsElliptic`, `center`) and `Langlands.Endoscopy.Data.Out`
(`MatrixLGroup.IsReductiveModel`, `EndoscopicDatum.dual_le`).

Source:

- R. Kottwitz, *Stable trace formula: cuspidal tempered terms*, Duke Math.
  J. 51 (1984), §7.1–7.6, pp. 629–631, and 8.1, p. 632. In 7.1 an
  endoscopic datum is a pair $(s,\rho)$ with $s\in\hat G/Z(\hat G)$
  semisimple and $\rho:\Gamma\to\mathrm{Out}(\hat H)$, where
  $\hat H=Z_{\hat G}(s)^0$. By (7.1.1), $\rho(\sigma)$ is induced by an element
  of the normalizer of $\hat H$ in ${}^L G$ lying over $\sigma$. Condition
  (7.1.2) says that $s\in Z(\hat H)/Z(\hat G)$ is $\Gamma$-fixed. In 7.2 an
  isomorphism $(s_1,\rho_1)\to(s_2,\rho_2)$ is an element $g\in\hat G$ with
  (7.2.1) $\mathrm{Int}(g)\hat H_1=\hat H_2$,
  (7.2.2) $\rho_2=\alpha\circ\rho_1$ for the isomorphism
  $\alpha:\mathrm{Out}(\hat H_1)\to\mathrm{Out}(\hat H_2)$ induced by
  $\mathrm{Int}(g)$, and
  (7.2.3) $\mathrm{Int}(g)(s_1)$ and $s_2$ have the same image in
  $\pi_0([Z(\hat H_2)/Z(\hat G)]^\Gamma)$.
  The group $\mathrm{Aut}(s,\rho)$ has identity component $\hat H$, and
  $A(s,\rho)=\mathrm{Aut}(s,\rho)/\hat H$. Section 7.3 says that for
  elliptic data, those with $(Z(\hat H)^\Gamma)^0\subseteq Z(\hat G)$,
  condition (7.2.3) may be replaced by (7.3.1)
  $\mathrm{Int}(g)(s_1)=s_2$ in $\hat G/Z(\hat G)$. Kottwitz's (7.6.1) is a
  canonical isomorphism $A(H,s,\eta)\cong A(s,\rho)$ for the endoscopic
  triple attached to $(s,\rho)$. By 8.1, $\lambda(H,s,\eta)$ is the order of
  $A(H,s,\eta)=\mathrm{Aut}(H,s,\eta)/H_{\mathrm{ad}}(F)$.

## Finite action

`MatrixLGroup.HasFiniteAction L` says that some subgroup $N$ of finite
index in $W$ has the following property: every element of the L-group lying
over $N$ acts on $\hat G$ by an inner automorphism of $\hat G$. In the
L-group $\hat G\rtimes W_F$ the group $W_F$ acts through $\mathrm{Gal}(E/F)$
for a finite Galois extension $E/F$. In any matrix realization of it, an
element over $w\in W_E$ is $(g,1)(1,w)$ with $(1,w)$ acting trivially on
$\hat G$, so the hypothesis holds with $N=W_E$. `MatrixLGroup` does not
include this property. The finiteness behind Kottwitz's 7.3, recalled
below, uses it.

## Definitions

Let `D` be an endoscopic datum, with $\mathcal G'=$ `D.group`,
$\hat G'=$ `D.dual` and $s=$ `D.s`. The action of $w\in W$ on $\hat G'$ and
on its centre is conjugation by the matrix coordinate $x_1$ of any
$x\in\mathcal G'$ over $w$.

- `dualCenter D` is the centre $Z(\hat G')$.
- `centerFixed D` is the preimage in $Z(\hat G')$ of
  $[Z(\hat G')/Z(\hat G)]^\Gamma$. It consists of the $z\in Z(\hat G')$ with
  $x_1zx_1^{-1}z^{-1}\in Z(\hat G)$ for all $x\in\mathcal G'$. Elements of
  $\hat G'\subseteq\mathcal G'$ act trivially on $Z(\hat G')$, so this is
  the fixed-point condition for the action of $W$ through $\rho$. The
  module proves that it is a subgroup. The commutator of a product is the
  product of the commutators because commutators with values in $Z(\hat G)$
  commute with $\hat G'\subseteq\hat G$.
- `CenterQuotient D` is the coset space of `centerFixed D` by its
  intersection with $Z(\hat G)$, with the quotient topology. When
  $Z(\hat G)\subseteq\hat G'$ this is $[Z(\hat G')/Z(\hat G)]^\Gamma$. That
  inclusion holds for standard data in a reductive model, see
  `Langlands.Endoscopy.Data.Out`. `componentClass D z` is the image of $z$
  in the set of connected components
  $\pi_0([Z(\hat G')/Z(\hat G)]^\Gamma)$. For a complex algebraic group the
  components in the analytic topology are the Zariski components.
- `IsKottwitzAut D g` is Kottwitz's conditions for $g$ to be an
  automorphism of the datum:
  - $g\in\hat G$ and $g\hat G'g^{-1}=\hat G'$ (7.2.1);
  - (7.2.2) for every $x\in\mathcal G'$ there is $y\in\hat G'$ such that
    conjugation by $gx_1g^{-1}$ and by $yx_1$ agree on $\hat G'$. Thus
    $\mathrm{Int}(g)\circ\rho(w)\circ\mathrm{Int}(g)^{-1}=\rho(w)$ in
    $\mathrm{Out}(\hat G')$, where $\rho(w)$ is the class of conjugation by
    $x_1$ for $x$ over $w$ (independent of $x$, since two such elements
    differ by $\hat G'$);
  - $s$ and $gsg^{-1}$ lie in `centerFixed D` and have the same
    `componentClass` (7.2.3). For standard data in a reductive model,
    $s\in Z(\hat G')$, and its fixedness modulo $Z(\hat G)$ is the field
    `conj` of the datum with a cocycle valued in $Z(\hat G)$, as in (7.1.2).

## Statement

`KottwitzAutStatement`: let `L` be a reductive matrix model
(`IsReductiveModel`) with finite action (`HasFiniteAction`), and let `D` be
an elliptic standard endoscopic datum for `L`. Then for every
$g\in\mathrm{GL}_n(\mathbb C)$, `D.IsKottwitzAut g` holds if and only if
`g ∈ D.aut`, i.e. $g\in\hat G$, $g\mathcal G'g^{-1}=\mathcal G'$ and
$gsg^{-1}\in Z(\hat G)s$.

Thus Kottwitz's $\mathrm{Aut}(s,\rho)$ is `D.aut`, and $A(s,\rho)$ is
`D.AutModDual`. With `StandardOutKernelStatement` and
`card_out_eq_of_outKernel_eq` from `Langlands.Endoscopy.Data.Out` and
Kottwitz's (7.6.1), this gives $|\mathrm{Out}(G')|=\lambda(H,s,\eta)$ for
elliptic standard data. That is the factor $\lambda^{-1}$ in the
coefficient $\iota(G,H)$.

The statement is derived from Kottwitz's definitions as follows; the
derivation is not in the source as a single result.

- Every $g\in$ `D.aut` satisfies (7.2.1) and (7.2.2) with
  $y=gx_1g^{-1}x_1^{-1}$. This $y$ lies in $\hat G'$ because
  $(g,1)x(g,1)^{-1}x^{-1}\in\mathcal G'$ lies over $1$. Condition (7.2.3)
  holds since $gsg^{-1}=zs$ with $z\in Z(\hat G)$. Here $s$ and $Z(\hat G)$
  lie in a maximal torus contained in $\hat G'$, and $Z(\hat G)$ is
  normalized by the L-group.
- Conversely, let $g$ satisfy (7.2.1) and (7.2.2). For $x\in\mathcal G'$
  the element $(yx_1)^{-1}gx_1g^{-1}$ lies in $\hat G$ and centralizes
  $\hat G'$. The centralizer of $\hat G'$ in $\hat G$ lies in $\hat G'$,
  because $\hat G'$ contains a maximal torus of $\hat G$. Hence
  $g\mathcal G'g^{-1}\subseteq\mathcal G'$. The map is fibrewise over $W$
  and restricts to a bijection of $\hat G'$, so it is onto. For (7.2.3),
  ellipticity and finite action make $[Z(\hat G')/Z(\hat G)]^\Gamma$
  finite, which underlies Kottwitz's 7.3. The image of $Z(\hat G')^\Gamma$ is a
  quotient of $\pi_0(Z(\hat G')^\Gamma)$, and the cokernel embeds in
  $H^1$ of a finite group with values in $Z(\hat G)$, which is finite.
  Its points are closed because $Z(\hat G)$ is closed. So
  $\pi_0([Z(\hat G')/Z(\hat G)]^\Gamma)$ is the group itself, and (7.2.3)
  becomes (7.3.1): $gsg^{-1}\in sZ(\hat G)$.

This file states the comparison and does not prove it. The only proofs in
it are the subgroup properties of `centerFixed`.
