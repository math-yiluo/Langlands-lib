# Choices of finite levels for local vanishing

This module collects the arithmetic choices of finite Galois levels used in
the proof of Proposition 3.4.5 of T. Kaletha, *Global rigid inner forms and
multiplicities of discrete automorphic representations*,
`kaletha-global-rigid-inner-forms-2018`, PDF SHA-256
`01d4056abd3b3319414a2125bf8b648b8236896048c83cd865e39eecd0ca1725`.
The module [LocalVanishingCharacters](LocalVanishingCharacters.md) uses
these choices to prove that the colimit of local $H^1$ of the character groups
vanishes. Kaletha deduces this vanishing in the proof of Proposition 3.4.5
from (3.13) and Lemmas 3.4.3 and 3.4.4(3).
The results here are standard facts about finite quotients of Galois groups,
proved for the levels of [Gerbe](../Gerbe.md) and the indices of
[Characters](Characters.md). The namespace is `Langlands.Endoscopy.Rigid.Global`.

## Fibres of transition maps

For finite levels $a\le b$ of a Galois extension $L/K$, the transition map
$\mathrm{Gal}(L/K)/b\to\mathrm{Gal}(L/K)/a$ has fibres of a common
cardinality (`card_fibre` in [Gerbe](../Gerbe.md)).

- `sum_quotMap_eq_card_fibre_smul`: summing a function pulled back along the
  transition map gives the cardinality of the fibre over $1$ times the sum
  of the function. The proof splits the sum over the fibres
  (`Finset.sum_fiberwise`).
- `card_fibre_mul_card`: this cardinality times the order of the smaller
  quotient is the order of the larger one, which is the previous statement
  for the constant function $1$.

## The decomposition map is a closed embedding

`exists_openNormalSubgroup_comap_le`: let $v$ be a place, $W$ an open
neighbourhood of $1$ in $\Gamma_v=\mathrm{Gal}(\overline{F_v}/F_v)$ and $L_0$
an open normal subgroup of $\Gamma=\mathrm{Gal}(\bar F/F)$. Then some open
normal subgroup $L\le L_0$ of $\Gamma$ satisfies
$\operatorname{decomp}_v^{-1}(L)\subseteq W$. The decomposition map is
continuous and injective (`decomp_injective` in
[DecompositionSection](DecompositionSection.md)) from a compact group to a
Hausdorff group, hence a closed embedding. So $W$ is the preimage of an open
set $U\ni 1$ of $\Gamma$. Mathlib's
`ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one` gives an open
normal subgroup $H\subseteq U$, and $L=H\cap L_0$.

## Open subgroups of every index at finite places

- `exists_openSubgroup_index_eq`: let $K$ be a field of characteristic zero
  that is the fraction field of a discrete valuation ring $W$, and $m>0$.
  Then $\mathrm{Gal}(\bar K/K)$ has an open subgroup of index $m$. For a
  uniformizer $\pi$ the polynomial $X^m-\pi$ is irreducible
  (`AlgebraicGeometry.FiniteEtale.irreducible_uniformizerBinomial`); for a
  root $\alpha$ the fixing subgroup of $K(\alpha)$ is open of index
  $[K(\alpha):K]=m$ (`IntermediateField.finrank_eq_fixingSubgroup_index`).
- `exists_openSubgroup_index_eq_finite`: the same for the completion
  $F_v$ at a finite place $v$, with $W$ its valuation ring.
- `exists_dvd_card_fibre`: let $i$ be an index, $v$ a finite place and
  $n>0$. Inside any open normal subgroup $L_0$ there is an open normal
  subgroup $L$ such that for every index $j\ge i$ whose level subgroup lies
  in $L$, the integer $n$ divides the cardinality of the fibres of the local
  transition map from the quotient of $\Gamma_v$ at $j$ to that at $i$.
  Take an open subgroup $U$ of $\Gamma_v$ of index $n$ times the order $q_i$
  of the local quotient at $i$, and $L$ with
  $\operatorname{decomp}_v^{-1}(L)\subseteq U$. Then $n q_i$ divides the
  order of the local quotient at $j$, which is the fibre cardinality times
  $q_i$ by `card_fibre_mul_card`.
- `exists_dvd_card_fibre_finset`: the same simultaneously for the finite
  places of a finite set of places, by induction over the set.

## Infinite places

- `card_galois_infinite_le_two`: at an infinite place $w$ the local Galois
  group has at most two elements. At a real place every element is $1$ or
  complex conjugation (`GaloisCohomology.eq_one_or_eq_closureConj`), at a
  complex place it is trivial (`GaloisCohomology.eq_one_of_isComplex`).
- `card_atPlace_quot_dvd_two`: hence the order of every local finite
  quotient at $w$ is $1$ or $2$, and divides $2$.
