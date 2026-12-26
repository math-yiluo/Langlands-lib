# Local classes of the characters of the band die at higher levels

This module proves, in explicit form, the vanishing of the colimit of
$H^1(\Gamma_v,M_{E,\dot S_E,N})$ used in the proof of Proposition 3.4.5 of
T. Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, `kaletha-global-rigid-inner-forms-2018`, PDF
SHA-256 `01d4056abd3b3319414a2125bf8b648b8236896048c83cd865e39eecd0ca1725`.
Kaletha deduces it from (3.13) and Lemmas 3.4.3 and 3.4.4(3). Lemma 3.4.4(3)
treats the larger module of functions whose sums over the places vanish.
The character group is the kernel of the local-sum map on that module.
Here we prove the vanishing directly for the character groups `M ι i` of
[Characters](Characters.md). The namespace is
`Langlands.Endoscopy.Rigid.Global`.

## Statement

`exists_inflate_eq_smul_sub_self`: let $v$ be a place, $i$ an index, and
$y:\Gamma_v\to M_i$ a locally constant crossed homomorphism,
$y(\sigma\tau)=y(\sigma)+\operatorname{decomp}_v(\sigma)\,y(\tau)$. Then there
are an index $j\ge i$ and $m\in M_j$ with
$$\operatorname{infl}_{i\to j}(y(\sigma))=\operatorname{decomp}_v(\sigma)\,m-m
\quad\text{for all }\sigma\in\Gamma_v.$$
So every class of $H^1(\Gamma_v,M_i)$ dies under inflation to some higher index.

## Coordinates

Write $\Gamma=\mathrm{Gal}(\bar F/F)$. An element of $M_{L,N,S}$ is a function
$\varphi:\mathrm{Place}\,F\to\Gamma/L\to\mathbb Q/\mathbb Z$ supported on $S$,
killed by $N$, whose sum over the places of $S$ vanishes at every coset and whose
local sums vanish. The group $\Gamma$ acts by
$(\sigma\varphi)(w,\theta)=\varphi(w,\sigma^{-1}\theta)$.

- `localSum ι k f w θ` is the local sum
  $\sum_{\tau}f(w,\theta\cdot\tau)$ over the local finite quotient at $w$,
  embedded in $\Gamma/L_k$. By `localSum_pull`, the local sum of a function
  pulled back from a smaller level is the fibre cardinality of the local
  transition map times the pulled back local sum
  (`sum_quotMap_eq_card_fibre_smul` in
  [LocalVanishingLevels](LocalVanishingLevels.md)). By `localSum_mul_incl`, a
  local sum is invariant under right translation by the local quotient.
- For $q>0$, `divNat q x` is a chosen solution of $q\,y=x$ in
  $\mathbb Q/\mathbb Z$ (`nsmul_divNat`). For every $q$, `divNat q 0 = 0`
  (`divNat_zero`).
- `smul_mul_quot`, `mem_of_smul_eq_self` and `quotMap_quotMap` are elementary
  facts about cosets of normal subgroups: left translation commutes with right
  multiplication, the stabilizer of a coset is the normal subgroup, and
  transition maps compose.

## Proof

1. **Explicit Shapiro lemma** (`exists_shapiro_primitive`). Suppose $y$
   vanishes on $\operatorname{decomp}_v^{-1}(L_k)$ for an index $k\ge i$.
   Choose a representative $r(\theta)$ of the $\Gamma_v$-orbit of each coset
   $\theta\in\Gamma/L_k$ and $\tau_\theta$ with
   $\operatorname{decomp}_v(\tau_\theta)\,r(\theta)=\theta$. Then
   $a(w,\theta)=-y(\tau_\theta)(w,\bar\theta)$, with $\bar\theta$ the image of
   $\theta$ at level $i$, satisfies
   $a(w,\operatorname{decomp}_v(\sigma)^{-1}\theta)-a(w,\theta)=y(\sigma)(w,\bar\theta)$.
   The proof applies the cocycle identity to $\tau_{\theta'}\rho=\sigma^{-1}\tau_\theta$,
   where $\rho$ fixes $r(\theta)$ and so lies in $\operatorname{decomp}_v^{-1}(L_k)$
   (`mem_of_smul_eq_self`). The function $a$ is supported on the places of $i$,
   killed by its exponent $N$, and its sums over the places vanish; only its
   local sums may fail to vanish.
2. Since $y$ is locally constant, the set where it vanishes is an open
   neighbourhood of $1$ in $\Gamma_v$. By `exists_openNormalSubgroup_comap_le`
   it contains the preimage of an open normal subgroup $L_1$ inside the level of
   $i$, and step 1 applies at the index with level $L_1$. Add an
   auxiliary finite place $v_0$ to the places $S$ of $i$, so
   $S'=S\cup\{v_0\}$, and use `exists_dvd_card_fibre_finset` to pass to
   $L_1'\le L_1$ at which the local degrees at the finite places of $S'$ are
   divisible by $N$. The local sums $\xi$ of the pull-back of $a$ at level
   $L_1'$ then vanish at the finite places, and $\xi$ is invariant under
   $\Gamma_v$ and under right translation by the local quotients.
3. Let $q_w>0$ be the order of the local quotient at $w$ and put
   $b(w,\theta)=\texttt{divNat}\,q_w\,\xi(w,\theta)$. Then
   $q_w b(w,\theta)=\xi(w,\theta)$. At finite places $b=0$.
   At an infinite place $q_w\mid 2$ (`card_atPlace_quot_dvd_two`), so $b$ is
   killed by $2N$. The function
   $a'=b-\delta_{v_0}\sum_{u\in S'}b(u,\cdot)$ is $\Gamma_v$-invariant, has
   vanishing sums over the places, and its local sums agree with those of the
   pull-back of $a$ away from $v_0$.
4. Choose $L\le L_1'$ at which the local degree at $v_0$ is divisible by $2N$,
   and let $j$ be the index $(L,2N,S')$. Then the difference $m$ of the
   pull-backs of $a$ and of $a'$ to level $L$ lies in $M_j$, and
   $\operatorname{decomp}_v(\sigma)\,m-m$ is the inflation of $y(\sigma)$.
