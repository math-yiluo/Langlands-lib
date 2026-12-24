# The map $H^1(u\to W, Z\to G)\to H^1(\Gamma,\bar G)$ for $Z = Z(G_{\mathrm{der}})$

This module proves the parts of Kaletha's Corollary 3.8 (*Rigid inner forms of
real and $p$-adic groups*, Ann. of Math. 2016, §3.2), stated in the Library as
[`DerivedCentreRigidificationStatement`](CorollaryStatement.md), that concern
the first map $H^1(u\to W, Z\to G)\to H^1(\Gamma,\bar G)$ and hold over every
local field once $G$ has a split maximal torus: its kernel is trivial. It also
provides the group-theoretic lemmas on rigid cocycles used for its injectivity
over $p$-adic fields in [`DerivedCentreFirstInjective`](DerivedCentreFirstInjective.md).
Here $\Gamma = \mathrm{Gal}(K/F)$, $W$ is the canonical extension of $\Gamma$
by $u$, and a rigid cocycle of $[Z\to G]$ is a cocycle $W\to G(K)$ whose
restriction to $u$ is an algebraic homomorphism with values in $Z(K)$.

## Points

- `isLocallyConstant_smul_affinePoint`: for a smooth affine group scheme $G$
  over $F$ and $g\in G(K)$, the orbit map $\sigma\mapsto\sigma(g)$ on
  $\Gamma$ is locally constant. The coordinates of $g$ are fixed by the fixing
  subgroup of a finite intermediate field
  (`IdentityComponent.exists_finite_fixing_algHoms`), which is a neighbourhood
  of $1$ in the Krull topology; translating gives local constancy at every
  $\sigma$.

## Rigid cocycles (abstract groups with a $\Gamma$-action)

- `exists_rigidCocycle_conj_of_range`: let $f : G'\to G$ be an injective
  equivariant homomorphism carrying $Z'$ into the central subgroup $Z$. If a
  rigid cocycle $z$ of $G$ satisfies $g^{-1}z(w)\,w(g)\in f(G')$ for all $w$,
  with $w\mapsto w(g)$ locally constant, and the restriction of $z$ to $u$ takes
  values in $f(Z')$, then $z$ is cohomologous to the image of a rigid cocycle of
  $[Z'\to G']$. The cocycle on $G'$ is $w\mapsto f^{-1}(g^{-1}z(w)\,w(g))$;
  on $u$, where $W$ acts trivially and $g^{-1}$ commutes with the central
  values, it equals the pullback of the algebraic homomorphism of $z$, which
  factors through a level because the level projections are surjective.
- `exists_isAlgebraicHom_inv_mul`: for algebraic homomorphisms
  $\varphi_1,\varphi_2 : u\to G$ with $\varphi_1$ taking values in a central
  subgroup $Z$, the pointwise quotient $x\mapsto\varphi_1(x)^{-1}\varphi_2(x)$
  is again an algebraic homomorphism, when the level projections are
  surjective. If $\varphi_1,\varphi_2$ factor through levels $i, j$ by
  $\psi_1,\psi_2$, the quotient factors through $i\vee j$; surjectivity of the
  level projection makes the values of $\psi_1$ central, which gives
  multiplicativity.
- `exists_rigidCocycle_quotient`: if two rigid cocycles $z_1, z_2$ of
  $[Z\to G]$, with $Z$ central, satisfy
  $z_1(w)^{-1}\,g^{-1}z_2(w)\,w(g)\in Z$ for all $w$, and $\sigma\mapsto\sigma(g)$
  is locally constant, then $e(w) = z_1(w)^{-1}\,g^{-1}z_2(w)\,w(g)$ is a rigid
  cocycle of $[Z\to G]$. The cocycle identity uses that the values of $e$ are
  central; on $u$, $e$ is $\varphi_1^{-1}\varphi_2$ for the algebraic
  homomorphisms $\varphi_1,\varphi_2$ of $z_1, z_2$, which is algebraic by the
  previous item.

## Trivial classes (namespace `Langlands.Endoscopy.Rigid`, schemes over $F$)

The setting is that of the Corollary: $G$ connected reductive over a local field
$F$ of characteristic $0$ with invariant `inv`, $K$ a separable closure, $W$
canonical, $d : D\to G$ the derived subgroup and $z_d : Z_d\to D$ its
scheme-theoretic centre, so that $Z = Z_d$ embeds centrally in $G$ by
$z_d\circ d$ ([`DerivedCentreStructure`](DerivedCentreStructure.md)).

- `derivedCentre_rigid_trivial_of_conj`: when $G$ has a split maximal torus
  $i : T\to G$, a rigid cocycle $z$ of $[Z\to G]$ such that
  $g^{-1}z(w)\,w(g)\in Z(K)$ for all $w$ and some $g\in G(K)$ has trivial class.
  The central subgroup $Z\to G$ factors through $T$ as
  `relativeMaximalTorusCentralFactor` $z_t : Z\to T$, a monomorphism; by
  `exists_rigidCocycle_conj_of_range` (with $f = i$ on $K$-points) the class of
  $z$ is the image of a class of $H^1(u\to W, Z\to T)$, which is a singleton by
  Kaletha's Proposition 3.5 (`splitTorusVanishing`). Its image is the trivial
  class.
- `derivedCentre_first_kernel`: when $G$ has a split maximal torus, a class of
  $H^1(u\to W, Z\to G)$ whose image under `schemeToQuotient` in
  $H^1(\Gamma,\bar G)$ is neutral is the trivial class. If
  $\bar b^{-1}\bar z(\sigma)\,\sigma(\bar b) = 1$, lift $\bar b$ to $g\in G(K)$
  ($q$ is surjective on $K$-points); then $g^{-1}z(w)\,w(g)$ lies in the kernel
  of $q$ on $K$-points, which is $Z(K)$, and the previous item applies.

No hypothesis on $F$ beyond those of the Corollary is used in this module: the
statements hold over real and $p$-adic fields alike.
