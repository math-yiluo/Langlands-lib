# The centre of the derived subgroup and the map $H^1(F,\bar G)\to H^1(F,G_{\mathrm{ad}})$

This module collects the structural input for Kaletha's Corollary 3.8
(*Rigid inner forms of real and $p$-adic groups*, Ann. of Math. 2016,
§3.2), stated in the Library as
[`DerivedCentreRigidificationStatement`](CorollaryStatement.md). The setting is
that of that statement: $G$ is connected reductive over a field $F$,
$d : D\to G$ its derived subgroup, $z_d : Z_d\to D$ the scheme-theoretic centre
of $D$, $q : G\to\bar G$ and $a : \bar G\to G_{\mathrm{ad}}$ homomorphisms
with $q\circ a$ an adjoint quotient, $q$ surjective on $K$-points, and the
kernel of $q$ on $K$-points equal to the image of $Z_d(K)$.

## Group schemes over a field (namespace `Langlands.GroupScheme`)

- `IsConnectedReductive.center_eq_comap_of_isDerivedSubgroup`: the centre of
  $D$ is the pullback along $d$ of the centre of $G$. The proof takes the
  central torus $Z$ of `reductiveCentralTorusSurjectivity`, for which
  $Z\times D\to G$ is surjective, hence an epimorphism
  (`epi_subgroupProductMap_of_surjective`), and applies
  `center_eq_comap_of_epi_subgroupProductMap`.
- `IsConnectedReductive.isCentral_derivedCentre`: $Z_d\to D\to G$ is central,
  by the previous item.
- `mono_derivedCentre`: $Z_d\to G$ is a monomorphism, as a composite of two
  closed immersions.
- `IsConnectedReductive.isFinite_derivedCentre`: $Z_d$ is finite over $F$.
  `derivedCentralIntersectionFiniteness` provides a finite closed subgroup $C$
  of $D$ whose range is the pullback of the centre of $G$; by the first item
  $C$ and $Z_d$ represent the same subgroup functor, so they are isomorphic
  (`SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy`) and finiteness
  transfers.
- `exists_affinePoint_lift` and `affinePointsTarget_surjective_of_isAlgClosed`:
  over an algebraically closed extension $K$ of $F$, a surjective,
  quasi-compact morphism locally of finite type lifts every $K$-point. The
  fibre over the point is a nonempty quasi-compact $K$-scheme locally of
  finite type; a closed point of it is a $K$-point (`pointOfClosedPoint`).
- `IsAdjointQuotient.affinePointsTarget_surjective`: an adjoint quotient is
  surjective on $K$-points for $K$ algebraically closed.
- `IsAdjointQuotient.mem_center_iff`: a point lies in the centre exactly when
  the adjoint quotient kills it (the kernel of an adjoint quotient is the
  centre).
- `IsConnectedReductive.exists_central_mul_derived`: for $K$ algebraically
  closed every $g\in G(K)$ is $c\cdot d(e)$ with $c$ central and
  $e\in D(K)$, by lifting $g$ along the surjection $Z\times D\to G$.

## The second map (namespace `Langlands.Endoscopy.Rigid`)

Write $\Gamma=\operatorname{Gal}(K/F)$ for an algebraically closed extension
$K$ of $F$.

- `derived_mem_pointSubgroup_of_adjoint`: a point $e\in D(K)$ with
  $d(e)$ killed by $q\circ a$ lies in the centre of $D$, so $d(e)$ lies in
  the image of $Z_d(K)$.
- `adjoint_kernel_commute`: the kernel of $\bar G(K)\to G_{\mathrm{ad}}(K)$ is
  central, since its preimage in $G(K)$ is the centre.
- `exists_adjoint_section`: $\bar G(K)\to G_{\mathrm{ad}}(K)$ has a
  $\Gamma$-equivariant homomorphic section. Every point of $G_{\mathrm{ad}}(K)$
  is the image of some $d(e)$ (by the two surjectivity facts above), and two
  such lifts differ by a point of $D(K)$ killed by $q\circ a$, which lies in
  $Z_d(K)$ and is therefore killed by $q$. So $y\mapsto q(d(e_y))$ is well
  defined, multiplicative and equivariant.
- `derivedCentre_second_surjective`: the map on locally constant
  $H^1(\Gamma,-)$ from $\bar G(K)$ to $G_{\mathrm{ad}}(K)$ is surjective, by
  `LocalDuality.mapContinuousH1_surjective_of_section`
  ([SectionH1](../LocalDuality/SectionH1.md)).
- `exists_equivariant_descend`: an equivariant homomorphism killing the
  kernel of an equivariant surjection factors through it equivariantly.
- `exists_finite_fixing_of_isLocallyConstant`: a locally constant function on
  $\Gamma$ equal to $1$ at the identity equals $1$ on the fixing subgroup of a
  finite intermediate field (`krullTopology_mem_nhds_one_iff`).
- `adjoint_kernel_coboundary`: if $G$ has a split maximal torus and $K/F$ is
  Galois, every locally constant cocycle $u$ with values in
  $\ker(\bar G(K)\to G_{\mathrm{ad}}(K))$ is $u(\sigma)=b^{-1}\sigma(b)$ with $b$
  in that kernel. `cocenterQuotientExistence` gives the quotient
  $r : G\to D'$ by the derived subgroup, with $D'$ a torus that is split
  because $G$ has a split maximal torus. Since $Z_d(K)$ lies in $D(K)$, $r$
  descends through $q$ to an equivariant $\bar r : \bar G(K)\to D'(K)$
  (`exists_equivariant_descend`), and $\bar r$ is injective on the kernel of
  $a$: a point of $G(K)$ killed by $q\circ a$ and by $r$ lies in $D(K)$ and
  hence in $Z_d(K)$. The cocycle $\bar r\circ u$ of the split torus $D'$ is
  trivial on the fixing subgroup of a finite extension, so Hilbert's
  Theorem 90 for split tori (`TorusH1.split_coboundary_of_finite`) writes it
  as $t^{-1}\sigma(t)$. Lift $t$ to $G(K)$ along the surjection $r$, write the
  lift as $c\cdot d(e)$ with $c$ central; then $b=q(c)$ is killed by $a$ and
  $\bar r(b)=t$, and injectivity of $\bar r$ on the kernel of $a$ gives
  $u(\sigma)=b^{-1}\sigma(b)$.
- `derivedCentre_second_injective`: if $G$ has a split maximal torus and
  $K/F$ is Galois, the map on locally constant $H^1$ is injective, by
  `LocalDuality.mapContinuousH1_injective_of_section` with the section,
  the centrality and the vanishing above.

Kaletha's proof of Corollary 3.8 derives both properties of the second map
from the decomposition $\bar G = G_{\mathrm{ad}}\times Z(G)/Z(G_{\mathrm{der}})$
and the vanishing of $H^1$ of the split torus $Z(G)/Z(G_{\mathrm{der}})$. The
module follows the same argument on $K$-points: the equivariant section
realises the decomposition, and the kernel of $a$, which is
$Z(G)(K)/Z_d(K)$, is identified through $\bar r$ with a group of points of
the split cocenter $G/G_{\mathrm{der}}$, where Hilbert's Theorem 90 applies.
