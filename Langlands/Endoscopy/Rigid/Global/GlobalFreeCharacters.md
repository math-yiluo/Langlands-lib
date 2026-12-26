# Free character coordinates for global vanishing

Module `Langlands.Endoscopy.Rigid.Global.GlobalFreeCharacters`.

Let $F$ be a number field with embeddings `ι`, $\Gamma = \mathrm{Gal}(\bar F/F)$, and let
`i : Index F` be a global index with finite quotient $Q_i = \Gamma/U_i$, exponent $N_i$ and
finite set of places $S_i$ ([Characters](Characters.md)). The character group
$M_i$ = `M ι i` consists of the functions $\varphi : \text{places} \times Q_i \to \mathbb{Q}/\mathbb{Z}$
that vanish off $S_i$, are killed by $N_i$, have sum zero over every coset of the local
quotient at every place, and have sum zero over $S_i$ for every $\theta \in Q_i$
(`characters`; Kaletha, *Global rigid inner forms and multiplicities of discrete automorphic
representations*, `kaletha-global-rigid-inner-forms-2018`, Lemma 3.4.1).

This module gives $M_i$ a presentation by unconstrained coordinates that is used for the
proof of global vanishing in [GlobalVanishingLevel](GlobalVanishingLevel.md). For a finite
place $v_0 \in S_i$, the group `free v₀ i` consists of the $N_i$-torsion functions supported
on the places of $S_i$ other than $v_0$ and other than the complex places, with no sum
condition. The map `balance` turns such a function into an element of $M_j$ for a suitable
refinement $j$ of $i$. The construction is internal to the Library; it replaces the duality
arguments of Kaletha pp. 35–36 by an explicit computation. The namespace is
`Langlands.Endoscopy.Rigid.Global`.

## Auxiliary results

- `sum_comp_quotMap_eq_zero h f hf hdiv`: for finite levels $a \le b$ and
  $f : \Gamma/a \to \mathbb{Q}/\mathbb{Z}$ killed by $n$, if $n$ divides the cardinality of
  every fibre of $\Gamma/b \to \Gamma/a$, then $\sum_{y \in \Gamma/b} f(\bar y) = 0$. The sum
  splits over the fibres, each contributing a multiple of $n$ times a value of $f$.
- `pairSetoid c hc`, `pairRep`, `pairRep_mul`, `pairRep_eq_or`: for an element $c$ of a group
  with $c^2 = 1$, the partition into the pairs $\{\theta, \theta c\}$ and a chosen
  representative of each pair; the representative of $\theta c$ is that of $\theta$ and it
  is $\theta$ or $\theta c$.
- `realEquiv`, `complexEquiv`, `localConj w`: the completion at a real place is $\mathbb{R}$,
  at a complex place $\mathbb{C}$; `localConj w` is complex conjugation in
  $\Gamma_w$ at a real place and $1$ at a complex place. `localConj_mul_self` says
  $(\text{localConj } w)^2 = 1$, and `eq_one_or_eq_localConj` that $\Gamma_w$ has no other
  elements (from `ArchimedeanGalois`).
- `decomp_localConj_apply ι w hw hk hζ`: at a real place $w$, the image of complex
  conjugation under $\mathrm{decomp}_w$ sends every root of unity $\zeta \in \bar F$ to
  $\zeta^{-1}$. The embedding of $\bar F$ into $\overline{F_w}$ intertwines the two actions
  (`decompositionHom_apply`), and complex conjugation inverts the roots of unity of
  $\mathbb{C}$ (`ArchimedeanGalois.conj_apply_of_pow_eq_one`).
- `conjQ ι i w`: the image $c_w \in Q_i$ of `localConj w`; `conjQ_mul_self`
  ($c_w^2 = 1$), `quotMap_conjQ` (compatibility with the maps $Q_j \to Q_i$),
  `conjQ_of_not_isReal` ($c_w = 1$ at complex places).
- By `smul_quot_eq_mul`, $\sigma \in \Gamma$ acts on $Q_i$ by left multiplication
  by its class. This action commutes with right multiplication by $c_w$
  (`smul_mul_quot` from `LocalVanishingCharacters`), as used in `diff_smul`.
- `sum_atPlace_inl`: at an infinite place the local quotient has one element if $c_w = 1$ and
  two elements $1, c_w$ otherwise, so a sum over it has one or two terms.

## Free coordinates and `balance`

- `freePlaces v₀ i`, `mem_freePlaces`: the places of $S_i$ other than $v_0$ and other than the
  complex places.
- `free v₀ i`: the additive group of functions $\psi$ on places $\times Q_i$ with values in
  $\mathbb{Q}/\mathbb{Z}$, killed by $N_i$ and vanishing off `freePlaces v₀ i`. The group
  $\Gamma$ acts by $(\sigma\psi)(v, \theta) = \psi(v, \sigma^{-1}\theta)$ (`free.smul_val`).
  `free_apply_inr_self` and `free_apply_of_not_mem` record the vanishing at $v_0$ and off
  $S_i$.
- `diff ι i ψ`: at an infinite place $w$, $\theta \mapsto \psi(w,\theta) - \psi(w, \theta c_w)$;
  at a finite place, $\psi$ itself.
- `balance ι v₀ i ψ`: equal to `diff` at every place $v \ne v_0$ (`balance_of_ne`), and at
  $v_0$ equal to $-\sum_{u \in S_i} \mathrm{diff}(\psi)(u, \theta)$ (`balance_self`).
- `diff_add`, `balance_add`, `diff_zero`, `balance_zero`, `diff_smul`, `balance_smul`,
  `order_smul_diff`, `order_smul_balance`: additivity, compatibility with the action of
  $\Gamma$, and $N_i$-torsion.
- `balance_free_of_not_mem`, `sum_balance_free`: for $\psi$ in `free v₀ i` and $v_0 \in S_i$,
  `balance ψ` vanishes off $S_i$ and has sum zero over $S_i$, by the definition of the value at
  $v_0$.

## Passing to characters

Let $i \le j$ with $S_j = S_i$, and assume that for every finite place $u \in S_i$ all fibres
of the map from the local quotient of $j$ at $u$ to that of $i$ have cardinality divisible by
$N_i$ (such $j$ exist by `exists_index_dvd_card_fibre` in
[GlobalDegreeGrowth](GlobalDegreeGrowth.md)).

- `sum_balance_inr`: at a finite place the sum of the pullback of `balance ψ` over a coset of
  the local quotient of $j$ is zero. The map from that coset to $Q_i$ factors through the local
  quotient of $i$, so `sum_comp_quotMap_eq_zero` applies.
- `sum_balance_inl`: at an infinite place $w$ the same sum is zero. By `sum_atPlace_inl` it is
  either a single value of `diff ψ` at a point where $c_w$ maps to $1$, which is
  $\psi(w,\theta) - \psi(w,\theta) = 0$, or
  $(\psi(\theta) - \psi(\theta c)) + (\psi(\theta c) - \psi(\theta c^2)) = 0$.
- `balance_comp_mem_characters`, `toCharacters h hpl hv₀ hdiv`: hence
  $(v, \theta) \mapsto \mathrm{balance}(\psi)(v, \bar\theta)$ lies in $M_j$, which gives an
  additive map `free v₀ i →+ M ι j`; `toCharacters_apply` is its formula and
  `toCharacters_smul` its $\Gamma$-equivariance (from `balance_smul`).

## Lifts, kernel and inflation

- `char_inl_of_conjQ_eq_one`, `char_inl_add`: for $\kappa \in M_i$ and an infinite place $w$,
  $\kappa(w, \cdot) = 0$ if $c_w = 1$, and $\kappa(w,\theta) + \kappa(w, \theta c_w) = 0$
  otherwise. Both are the local sum condition of `characters` together with
  `sum_atPlace_inl`.
- `liftFun`, `liftFun_mem_free`, `lift v₀ : M ι i →+ free v₀ i`, `lift_val`: at an infinite
  place keep $\kappa(w,\theta)$ when $\theta$ is the chosen representative of
  $\{\theta, \theta c_w\}$ and put $0$ otherwise; at finite places $u \ne v_0$ keep
  $\kappa(u, \theta)$; put $0$ at $v_0$.
- `diff_lift`, `balance_lift`: $\mathrm{diff}(\mathrm{lift}\,\kappa) = \kappa$ away from $v_0$
  (at an infinite place by `pairRep_eq_or` and `char_inl_add`), and so
  $\mathrm{balance}(\mathrm{lift}\,\kappa) = \kappa$ when $v_0 \in S_i$, the value at $v_0$
  coming from the condition $\sum_{v \in S_i} \kappa(v, \theta) = 0$.
- `free_inr_of_balance_eq_zero`, `free_inl_mul_conjQ_of_balance_eq_zero`: if
  $\mathrm{balance}(\psi) = 0$ then $\psi$ vanishes at all finite places and
  $\psi(w, \theta c_w) = \psi(w, \theta)$ at infinite places.
- `freePlaces_mono`, `comp_quotMap_mem_free`, `inflFree v₀ h`, `inflFree_apply`,
  `inflFree_smul`, `diff_inflFree`, `balance_inflFree`: for $i \le i'$, pulling back along
  $Q_{i'} \to Q_i$ maps `free v₀ i` to `free v₀ i'` equivariantly; it commutes with `diff`,
  and with `balance` when $S_{i'} = S_i$.
