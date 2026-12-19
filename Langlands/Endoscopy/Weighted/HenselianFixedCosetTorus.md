# The torus case of the fixed-coset assertion

This module proves `henselianFixedCosetTorus :
HenselianFixedCosetTorusStatement` (namespace `Langlands.Endoscopy.Weighted`,
statement in the module `HenselianFixedCoset`), the torus case of the
fixed-coset assertion of Waldspurger, *Endoscopie et changement de
caractéristique: intégrales orbitales pondérées* (2006), Lemma 5.7(i), over a
strictly Henselian Noetherian valuation domain $R$ with fraction field $K$ of
characteristic zero. It also proves two auxiliary lemmas.

## Auxiliary lemmas

- `units_integral_or_exists_uniformizer`: let $R$ be a Noetherian valuation
  domain with fraction field $K$. Either every unit of $K$ is the image of a
  unit of $R$, or there is $c \in K^\times$ such that every $x \in K^\times$ is
  $x = v\,c^{n}$ with $v \in R^\times$ and $n \in \mathbb{Z}$, and
  $v = c^{n}$ with $v \in R^\times$ forces $n = 0$. If $R$ is a field, write
  $x = a/b$ with $a, b \in R$ nonzero; both are units. Otherwise $R$ is a
  discrete valuation ring (`IsDiscreteValuationRing.TFAE`), $c$ is the image of
  a uniformizer $\varpi$ (`IsDiscreteValuationRing.exists_irreducible`), and
  `IsDiscreteValuationRing.eq_unit_mul_pow_irreducible` writes the numerator and
  denominator of $x$ as units times powers of $\varpi$. If $v = c^{n}$ with
  $n \neq 0$, then a unit of $R$ (namely $v$ or $v^{-1}$) equals
  $\varpi^{k+1}$, so $\varpi$ would be a unit, which an irreducible element is
  not.
- `SubgroupFunctor.IsRepresentedBy.iso_hom_comp`: if $i$ represents a subgroup
  functor $F$ and $e$ is an isomorphism of group schemes, then $e \circ i$
  (first $e$, then $i$) represents $F$: it is a monomorphism, and its range is
  that of $i$ (`SubgroupFunctor.range_iso_comp`).

## Proof of the torus case

Fix the data of the statement: $\alpha$ preserves the model $M$, $\lambda$ is
an $\alpha$-fixed cocharacter of $G$ that is the generic fibre of a
cocharacter of $M$, and $t : T_R \to M$ is a closed split torus whose generic
fibre represents $Z_G(\lambda)$. Let $z \in Z_G(\lambda)(K)$ with
$z^{-1}\alpha(z) \in M(R)$.

1. Choose an isomorphism $T_R \cong \mathbb{G}_m^I$ and let
   $j : \mathbb{G}_m^I \to M$ be its inverse followed by $t$; it is a closed
   subgroup (an isomorphism followed by a closed immersion). Its generic fibre
   $\psi = $ `M.genericSplitTorusHom j` differs from the generic fibre of $t$ by
   an isomorphism, so it represents $Z_G(\lambda)$ by `iso_hom_comp`.
2. Let $P : (K^\times)^I \to G(K)$ be the homomorphism sending $s$ to the image
   under $\psi$ of the torus point with coordinates $s$; it agrees with
   `M.genericSplitTorusValue j`. By
   `IntegralModel.genericSplitTorusValue_mem_integralPoints_iff`, $P(s) \in M(R)$
   exactly when every coordinate of $s$ is the image of a unit of $R$. Every
   value of $P$ lies in $Z_G(\lambda)(K)$, and $z = P(s)$ for some $s$ because
   $z$ lies in the range of $\psi$.
3. If $R$ is a field, $z \in M(R)$ by step 2, and $d = 1$ works. Otherwise take
   $c$ from `units_integral_or_exists_uniformizer` and write
   $s = c^{n} \cdot a$ with $n \in \mathbb{Z}^I$ and $a$ a family of images of
   units of $R$; thus $P(a) \in M(R)$ and $\alpha(P(a)) \in M(R)$
   (`IntegralModel.Hom.map_mem_integralPoints`).
4. Let $\nu$ be the cocharacter $s \mapsto (s^{n_k})_k$ of $\mathbb{G}_m^I$
   (`splitTorus.cocharacterLatticeEquiv`) and $w = \psi \circ \nu$, a
   cocharacter of $G$. Evaluated at the point $x$ of $\mathbb{G}_m$ with
   coordinate $c$, a cocharacter $\psi \circ \nu_m$ gives $P(c^{m})$
   (`splitTorus.pointsEquiv_cocharacterLatticeEquiv_symm`); in particular
   $w(x) = P(c^{n})$.
5. The range of $\alpha \circ w$ lies in $Z_G(\lambda)$: $w$ takes values in
   $Z_G(\lambda)$, and $\alpha$ maps $Z_G(\lambda)$ into
   $Z_G(\lambda \circ \alpha) = Z_G(\lambda)$
   (`Dynamic.centralizer_le_comap`). So $\alpha \circ w$ factors as
   $\psi \circ \nu'$ (`SubgroupFunctor.IsRepresentedBy.factorHom`), and
   $\nu' = \nu_m$ for some $m \in \mathbb{Z}^I$; hence
   $\alpha(P(c^{n})) = P(c^{m})$.
6. From $z = P(c^{n})P(a)$,
   $P(c^{-n}c^{m}) = P(a)\,\bigl(z^{-1}\alpha(z)\bigr)\,\alpha(P(a))^{-1} \in M(R)$.
   By step 2 each coordinate $c^{m_k - n_k}$ is the image of a unit of $R$, so
   $m = n$. Hence $\nu' = \nu$ and $\alpha \circ w = w$.
7. The cocharacter $w$ is a morphism from the connected scheme $\mathbb{G}_m$
   into $G$, fixed by $\alpha$ and sending the unit to the unit.
   `IsConnectedFixed.exists_eq_of_connected` gives $d \in D(K)$ with
   $i(d) = w(x) = P(c^{n})$. Then $i(d) \in Z_G(\lambda)(K)$ and
   $i(d)^{-1} z = P(a) \in M(R)$.
