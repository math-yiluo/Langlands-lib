# Fixed cosets over a strictly Henselian ring from their ingredients

This module proves `henselianFixedCosetReduction :
HenselianFixedCosetReductionStatement` (namespace
`Langlands.Endoscopy.Weighted`, statement in the module
`HenselianFixedCoset`): the fixed-coset assertion
`HenselianFixedCosetStatement` follows from `Dynamic.IntegralLimitStatement`,
`HenselianFixedCosetRegularCocharacterStatement`,
`HenselianFixedCosetTorusStatement` and
`HenselianFixedCosetUnipotentStatement`. It also proves two auxiliary lemmas.

## Auxiliary lemmas

- `IsConnectedFixed.comp_eq`: if `IsConnectedFixed α i`, then
  `i ≫ α.asIso.hom = i`. The representing map `g` of the fixed subgroup
  functor has range equal to `endomorphismFixedSubgroup α.asIso.hom`, so
  `g ≫ α.asIso.hom = g` by `range_le_endomorphismFixedSubgroup_iff`, and $i$
  factors through $g$.
- `baseChangeCocharacter_comp_modelHom`: for a model homomorphism
  `e : N.Hom M i` and a cocharacter $\chi$ of `N.group`, the generic fibre of
  $\chi \circ e$ read in $G$ is the generic fibre of $\chi$ read in $D$,
  followed by $i$. This is functoriality of base change and the compatibility
  square `e.generic_comm`.

## Proof of the reduction

Fix the data of `HenselianFixedCosetStatement` and $x \in G(K)$ with
$x^{-1}\alpha(x) \in M(R)$. Write $a$ for the action of $\alpha$ on $G(K)$; it
preserves $M(R)$ by `IntegralModel.Hom.map_mem_integralPoints`.

1. The regular-cocharacter statement gives a cocharacter $\chi_N$ of `N.group`
   and a closed split torus $t : T_R \to M$ whose generic fibre represents
   $Z_G(\lambda)$, where $\lambda$ is the generic fibre of
   $\chi = \chi_N \circ e$; these are passed on unchanged to the torus
   statement in step 4. By the two auxiliary lemmas,
   $\lambda = (\ldots) \circ i$ and $\lambda \circ \alpha = \lambda$. Hence
   `Dynamic.HasLimit.comp_hom` shows that $a$ carries a point with limit $l$
   to a point with limit $a(l)$, and $a(j(d)) = j(d)$ for $d \in D(K)$.
2. The integral Iwasawa factorization
   `HenselianParabolicCovering.exists_integral_mul_parabolic` applied to
   $x^{-1}$ gives $x = q\,k$ with $q \in P_G(\lambda)(K)$ and $k \in M(R)$.
   Let $z$ be a limit of $q$ (`Dynamic.exists_hasLimit`); it lies in
   $Z_G(\lambda)(K)$ (`Dynamic.HasLimit.mem_centralizer`).
3. $q^{-1} a(q) = k\,(x^{-1}a(x))\,a(k)^{-1} \in M(R)$, and it has the limit
   $z^{-1} a(z)$ (`Dynamic.HasLimit.inv`, `Dynamic.HasLimit.mul`). By
   `Dynamic.IntegralLimitStatement`, $z^{-1}a(z) \in M(R)$.
4. The torus statement gives $d \in D(K)$ with $w = j(d) \in Z_G(\lambda)(K)$
   and $w^{-1} z \in M(R)$.
5. Put $u' = w^{-1}(q z^{-1}) w$ and $k' = (w^{-1} z)\, k \in M(R)$. Since
   $q z^{-1}$ has limit $1$ and $w$ is its own limit, $u'$ has limit $1$, so
   $u' \in U_G(\lambda)(K)$ (`Dynamic.mem_unipotent`). The group identity
   $x = w\, u'\, k'$ and $a(w) = w$ give
   $u'^{-1} a(u') = k'\,(x^{-1}a(x))\,a(k')^{-1} \in M(R)$.
6. The unipotent statement gives $d' \in D(K)$ with $j(d')^{-1} u' \in M(R)$,
   and $x = j(d d')\,\bigl(j(d')^{-1} u'\, k'\bigr)$ is the required
   factorization.
