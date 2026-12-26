# Duals of the free coordinates

Module `Langlands.Endoscopy.Rigid.Global.GlobalVanishingDual`.

This module provides the group in which the proof of global vanishing in
[GlobalVanishingLevel](GlobalVanishingLevel.md) produces its crossed homomorphism: the
characters of the free coordinates `free v₀ i` of
[GlobalFreeCharacters](GlobalFreeCharacters.md) with values in $\bar F^\times$. It shows that
this group is coinduced from the subgroup $U_i$ of the index $i$, in the explicit form required
by `exists_coboundary_of_coinduced` of [CoinducedCocycle](CoinducedCocycle.md), and it
introduces the elements and Galois elements used for the kernel of `balance`. All results are
internal. The namespace is `Langlands.Endoscopy.Rigid.Global`; $\Gamma = \mathrm{Gal}(\bar F/F)$.

## Characters with values in $\bar F^\times$

- `Dual F A`: the homomorphisms from an abelian group $A$ (written multiplicatively) to
  $\bar F^\times$, a commutative group under pointwise multiplication. `Dual.eval`,
  `eval_add`, `eval_zero`, `eval_nsmul`, `eval_sum`, `mul_eval`, `inv_eval`, `one_eval`,
  `prod_eval` and `Dual.ext` describe evaluation; `ofEval` builds a character from an additive
  function, and `comap f` (with `comap_eval`) is the dual of a homomorphism $f$.
- If $\Gamma$ acts on $A$, it acts on `Dual F A` by $(\sigma x)(a) = \sigma(x(\sigma^{-1}a))$
  (`smul_eval`).
- `pull Θ`, `pull_eval`, `pull_smul`: for a homomorphism $\Theta : A \to M_j$ into the character
  group of a level $j$ ([Characters](Characters.md)), a point of that level
  (`LevelPoints ι j`, a homomorphism $M_j \to \bar F^\times$) gives the character
  $a \mapsto x(\Theta(a))$ of $A$. If $\Theta$ is $\Gamma$-equivariant, so is `pull Θ`.

## Crossed homomorphisms

For a group $G$ acting on a commutative group $X$ and $z$ with
$z(\sigma\tau) = z(\sigma)\,\sigma z(\tau)$:

- `cocycle_one`: $z(1) = 1$.
- `cocycle_mul_of_mem`: if $u$ lies in a subgroup acting trivially on $X$, then
  $z(u\sigma) = z(u)z(\sigma)$.
- `cocycle_conj`: if that subgroup $U$ is normal and $d \in U$, then
  $z(t d t^{-1}) = t \cdot z(d)$. Expand both sides of $z(td) = z((tdt^{-1})t)$ with the cocycle
  identity, and use that $t d t^{-1} \in U$ acts trivially and that
  $1 = z(tt^{-1}) = z(t)\,t z(t^{-1})$.

## Coinduction

- `smul_one_quot`: $g \cdot 1 = \bar g$ in $G/U$.
- `restrictAt v₀ θ₀`, `restrictAt_mem`, `restrictAt_val`: the endomorphism of `free v₀ i` keeping
  the coordinates at one coset $\theta_0 \in Q_i$ and putting $0$ elsewhere.
- `smul_restrictAt_one`: $g \cdot \mathrm{restrictAt}_1(g^{-1}\psi) = \mathrm{restrictAt}_{\bar g}(\psi)$.
- `sum_restrictAt`: $\sum_{\theta_0 \in Q_i} \mathrm{restrictAt}_{\theta_0}(\psi) = \psi$.
- `dualAtOne`: the dual of $\mathrm{restrictAt}_1$ on `Dual F (free v₀ i)`.
- `prod_dualAtOne`: for every character $x$,
  $\prod_{\theta \in \Gamma/U_i} r_\theta \cdot \mathrm{dualAtOne}(r_\theta^{-1} x) = x$, with
  $r_\theta$ = `θ.out`. Evaluated at $\psi$, the factor at $\theta$ is
  $x(\mathrm{restrictAt}_{\theta}(\psi))$ by `smul_restrictAt_one`, and the product is
  $x(\psi)$ by `sum_restrictAt`. This is the hypothesis on $\pi$ in
  `exists_coboundary_of_coinduced`.

## Elements supported on one pair at an infinite place

Let $c_w \in Q_i$ be the image of complex conjugation at the infinite place $w$ (`conjQ`).

- `pairPart ι κ w θ₀`, `pairPart_mem`, `pairPart_val`: for $\kappa$ in `free v₀ i`, the element
  $a(\delta_{\theta_0} + \delta_{\theta_0 c_w})$ at the place $w$ and $0$ elsewhere, where
  $a = \kappa(w, \theta_0)$.
- `diff_pairPart`, `balance_pairPart`: `diff` and hence `balance` vanish on it, since it takes the
  same value at $\theta$ and $\theta c_w$.
- `conj_mul_eq_iff`, `conj_mul_mul_eq_iff`: for $c^2 = 1$,
  $\theta_0 c \theta_0^{-1}\theta = \theta_0 \iff \theta c = \theta_0$ and
  $\theta_0 c \theta_0^{-1}\theta c = \theta_0 \iff \theta = \theta_0$.
- `pairConj w θ₀`: $r\,\mathrm{decomp}_w(\text{localConj } w)\,r^{-1}$ with $r$ a lift of
  $\theta_0$ to $\Gamma$; `pairConj_quot`: its image in $Q_i$ is $\theta_0 c_w \theta_0^{-1}$.
- `pairConj_smul_pairPart`: `pairConj w θ₀` fixes `pairPart ι κ w θ₀`, since by the two
  previous identities its action exchanges $\delta_{\theta_0}$ and $\delta_{\theta_0 c_w}$.
- `pairConj_apply`: at a real place `pairConj w θ₀` sends every root of unity $x$ to $x^{-1}$:
  $r^{-1}x$ is a root of unity, inverted by $\mathrm{decomp}_w(\text{localConj } w)$
  (`decomp_localConj_apply`).
- `sum_pairPart`: if $\kappa(w, \theta c_w) = \kappa(w, \theta)$ for all infinite $w$ and
  $\kappa$ vanishes at all finite places, then
  $\sum_w \sum_{\theta_0} \mathrm{pairPart}(\kappa, w, \theta_0) = 2\kappa$: at $(w, \theta)$
  the sum is $\kappa(w,\theta) + \kappa(w, \theta c_w)$.
