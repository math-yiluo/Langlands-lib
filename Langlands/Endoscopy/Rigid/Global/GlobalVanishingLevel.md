# Global vanishing at one finite level

Module `Langlands.Endoscopy.Rigid.Global.GlobalVanishingLevel`.

Let $F$ be a number field with embeddings `ι`, $\Gamma = \mathrm{Gal}(\bar F/F)$, and let
$c : \Gamma \to P_{\dot V}(\bar F)$ be a continuous crossed homomorphism to the global rigid
band of [Band](Band.md). Assume local vanishing at every finite place $v$: every continuous
crossed homomorphism $\Gamma_v \to P_{\dot V}(\bar F)$, for the action through
$\mathrm{decomp}_v$, is principal (`LocalBandH1Vanishes ι (.inr v)`, the content of Kaletha,
*Global rigid inner forms and multiplicities of discrete automorphic representations*,
`kaletha-global-rigid-inner-forms-2018`, Proposition 3.4.5, at finite places). This module
proves that the projection of $c$ to every finite level containing a finite place is principal,
and deduces `GlobalBandH1Vanishes ι` with
[GlobalVanishingReduction](GlobalVanishingReduction.md).

Kaletha's proof of Proposition 3.4.6 (pp. 35–36) uses Poitou–Tate duality for the kernel of
localization and treats the real places separately. The proof here is different: it uses the
free coordinates of [GlobalFreeCharacters](GlobalFreeCharacters.md), the coinduced structure
of their dual ([GlobalVanishingDual](GlobalVanishingDual.md),
[CoinducedCocycle](CoinducedCocycle.md)) and the Chebotarev density theorem in the form
`dense_conjugates_globalGeometricFrobenius_degreeOne`. The namespace is
`Langlands.Endoscopy.Rigid.Global`.

## Frobenius elements

- `exists_frobenius_eq_conj_decomp v`: the chosen global geometric Frobenius at a finite place
  $v$ is conjugate in $\Gamma$ to $\mathrm{decomp}_v$ of the chosen local geometric Frobenius
  lift. Two embeddings of $\bar F$ over $F$ into $\overline{F_v}$ differ by an element $s$ of
  $\Gamma$ (`exists_eq_comp_of_normal`), which conjugates the decomposition maps
  (`decompositionHom_comp`); for Mathlib's embedding the decomposition map is
  `Field.absoluteGaloisGroup.map` (`PlaceEmbeddings.decompositionHom_standard_finite`), through
  which the global Frobenius is defined.
- `exists_conj_decomp_mem hO hne`: every nonempty open subset of $\Gamma$ contains
  $t\,\mathrm{decomp}_v(g)\,t^{-1}$ for some finite place $v$, $g \in \Gamma_v$ and
  $t \in \Gamma$, because the conjugates of the global Frobenius elements are dense.

## Levels fixing roots of unity

- `rootsSubgroup U n`: the elements of an open normal subgroup $U$ of $\Gamma$ fixing all $n$-th
  roots of unity; it is open (the stabilizer of each of the finitely many roots is open) and
  normal.
- `rootIndex h`, `le_rootIndex`, `rootIndex_order`, `rootIndex_fix`: for an index $h$ with
  exponent $N$, the refinement with subgroup `rootsSubgroup` of that of $h$ for $n = 4N$,
  exponent $4N$ and the same places. Its subgroup fixes the roots of unity of order $4N$.
- `exists_four_nsmul_eq`, `quarter`, `quarter_zero`, `four_nsmul_quarter`: every element of
  $\mathbb{Q}/\mathbb{Z}$ has a quarter, chosen with $\mathrm{quarter}(0) = 0$.

## The crossed homomorphism on the dual of the free coordinates

Fix a finite place $v_0$ and an index $i$ whose subgroup $U_i$ fixes the roots of unity of order
$N_i$ (hypothesis `hroots`).

- `smul_free_of_mem`, `nsmul_free_eq_zero`, `eval_pow_order`, `smul_dual_of_mem`: $U_i$ acts
  trivially on `free v₀ i`, the values of characters of `free v₀ i` are $N_i$-th roots of unity,
  and so $U_i$ acts trivially on `Dual F (free v₀ i)`.
- `freeCocycle Θ c σ`: for a $\Gamma$-equivariant $\Theta$ : `free v₀ i →+ M ι j`, the character
  $\mathrm{pull}_\Theta(\mathrm{proj}_j(c(\sigma)))$, that is $\psi \mapsto
  \mathrm{proj}_j(c(\sigma))(\Theta\psi)$. `freeCocycle_mul`: it is a crossed homomorphism.
- `freeCocycle_decomp_eq_one`: if $\mathrm{decomp}_v(g) \in U_i$ for a finite place $v$, then
  `freeCocycle Θ c` is $1$ at $\mathrm{decomp}_v(g)$. Local vanishing writes
  $c(\mathrm{decomp}_v(g')) = p^{-1}\cdot\mathrm{decomp}_v(g')\,p$ for all $g'$, so the value is
  $y^{-1}\cdot\mathrm{decomp}_v(g)\,y$ with $y = \mathrm{pull}_\Theta(\mathrm{proj}_j(p))$, and
  $\mathrm{decomp}_v(g) \in U_i$ acts trivially.
- `freeCocycle_eq_one_of_mem`: `freeCocycle Θ c` is trivial on $U_i$. For $u \in U_i$, the set
  $W$ of $x \in U_i$ with $\mathrm{proj}_j(c(x)) = 1$ is open ($c$ is continuous and the level
  is discrete), and $u \in uW$. By `exists_conj_decomp_mem`, $uW$ contains
  $x = t\,\mathrm{decomp}_v(g)\,t^{-1}$. Then $x \in U_i$, hence $\mathrm{decomp}_v(g) \in U_i$
  by normality, and `cocycle_conj` with the previous item gives $z(x) = 1$ for
  $z$ = `freeCocycle Θ c`. Also $z(u^{-1}x) = 1$ because $u^{-1}x \in W$. Finally
  $z(x) = z(u)\,z(u^{-1}x)$ by `cocycle_mul_of_mem`, so $z(u) = 1$.
- `exists_freeCocycle_eq`: hence $z(\sigma) = q^{-1}\cdot\sigma q$ for one
  $q \in$ `Dual F (free v₀ i)`, by `exists_coboundary_of_coinduced` with $U = U_i$ and
  $\pi$ = `dualAtOne` (`prod_dualAtOne`).

## The coboundary on the kernel of `balance`

- `sq_eval_eq_one`: if $\Theta(T) = 0$, $\sigma^{-1}T = T$ and $\sigma$ inverts the roots of
  unity of order $N_i$, then $q(T)^2 = 1$. Indeed $z(\sigma)(T) = 1$ because $\Theta(T) = 0$,
  while $z(\sigma)(T) = q(T)^{-1}\,\sigma(q(\sigma^{-1}T)) = q(T)^{-2}$.
- `quarterFun_mem`, `eval_inflFree_eq_one`: let $h \le i$ with $N_i = 4N_h$ and
  $\Theta(T) = 0$ whenever $\mathrm{balance}(T) = 0$. If $\varphi \in$ `free v₀ h` has
  $\mathrm{balance}(\varphi) = 0$, then $q$ is $1$ on its inflation to $i$. Let $\kappa$ be the
  quarter of the inflation, so $4\kappa$ is the inflation. By the description of the kernel of
  `balance` in [GlobalFreeCharacters](GlobalFreeCharacters.md), $\kappa$ vanishes at finite
  places and is invariant under $\theta \mapsto \theta c_w$ at infinite places, so
  $2\kappa = \sum_{w,\theta_0}\mathrm{pairPart}(\kappa, w, \theta_0)$ (`sum_pairPart`). Each
  `pairPart` is $0$ unless $w$ is real, and then it is killed by `balance`, fixed by
  `pairConj w θ₀`, which inverts roots of unity; so $q$ has square $1$ on it. Therefore
  $q(\text{inflation}) = q(2\kappa)^2 = \prod q(\mathrm{pairPart})^2 = 1$.

## Assembly

- `balance_sub`, `balance_smul_lift_sub`: `balance` is additive, and
  $\sigma\,\mathrm{lift}(\kappa) - \mathrm{lift}(\sigma\kappa)$ lies in the kernel of `balance`,
  since both terms have image $\sigma\kappa$ (`balance_smul`, `balance_lift`).
- `exists_level_coboundary_of_mem hloc c hc hcoc h hv₀`: if the index $h$ contains the finite
  place $v_0$, then $\mathrm{proj}_h(c(\sigma)) = r^{-1}\cdot\sigma r$ for one point $r$ of level
  $h$. Let $i$ = `rootIndex h` and choose $j \ge i$ with the same places and local degrees at
  the finite places of $i$ divisible by $N_i$ (`exists_index_dvd_card_fibre`). Let
  $\Theta$ = `toCharacters`, which is equivariant and kills the kernel of `balance`, and let
  $q$ be given by `exists_freeCocycle_eq`. Define $r(\kappa) = q(\mathrm{infl}(\mathrm{lift}\,\kappa))$
  for $\kappa \in M_h$, a homomorphism $M_h \to \bar F^\times$. Since
  $\Theta(\mathrm{infl}(\mathrm{lift}\,\kappa))$ is the inflation of $\kappa$ to $j$
  (`balance_inflFree`, `balance_lift`), evaluating $\mathrm{proj}_h(c(\sigma))$ at $\kappa$ gives
  $z(\sigma)(\mathrm{infl}(\mathrm{lift}\,\kappa)) =
  q(\mathrm{infl}\,\mathrm{lift}\,\kappa)^{-1}\,\sigma\,q(\mathrm{infl}(\sigma^{-1}\mathrm{lift}\,\kappa))$.
  Write $\sigma^{-1}\mathrm{lift}\,\kappa = \mathrm{lift}(\sigma^{-1}\kappa) + T$ with $T$ in the
  kernel of `balance`; by `eval_inflFree_eq_one` the factor from $T$ is $1$, and the result is
  $(r^{-1}\cdot\sigma r)(\kappa)$.
- `exists_level_coboundary`: every index $h$ has a refinement containing a finite place (add one
  place $v_0$ to its places), so cofinally many projections of $c$ are principal.
- `globalBandH1Vanishes_of_localBandH1Vanishes hloc`: local vanishing at all finite places
  implies `GlobalBandH1Vanishes ι`, by `globalBandH1Vanishes_of_forall_level`.
