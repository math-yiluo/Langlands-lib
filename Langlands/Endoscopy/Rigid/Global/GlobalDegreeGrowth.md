# Global levels with prescribed divisibility of local degrees

Module `Langlands.Endoscopy.Rigid.Global.GlobalDegreeGrowth`.

Let $F$ be a number field, $\Gamma = \mathrm{Gal}(\bar F/F)$, and fix embeddings
`ι : PlaceEmbeddings F (AlgebraicClosure F)` with decomposition maps
$\mathrm{decomp}_v : \Gamma_v \to \Gamma$. This module shows that a finite level of
[Characters](Characters.md) can be refined, without changing its exponent or its places, so
that at finitely many given finite places all fibres of the induced map of local finite
quotients have cardinality divisible by a given $N > 0$. The results are internal; they
globalize [LocalDegreeGrowth](LocalDegreeGrowth.md) and are used in
[GlobalFreeCharacters](GlobalFreeCharacters.md). The namespace is
`Langlands.Endoscopy.Rigid.Global`.

## Declarations

- `exists_openNormalSubgroup_preimage_subset f hf hW h1`: let $f : G \to H$ be an injective
  continuous homomorphism from a compact group to a compact, Hausdorff, totally disconnected
  topological group, and $W$ an open neighbourhood of $1$ in $G$. Then
  $f^{-1}(U) \subseteq W$ for some open normal subgroup $U$ of $H$.
- `card_fibre_eq_relIndex h x`: for finite levels $a \le b$ of a Galois extension (`Level`
  in [Gerbe](../Gerbe.md)), every fibre of the transition map of finite quotients has
  cardinality $[a : b]$, the index of the subgroup of $b$ in that of $a$.
- `exists_openNormalSubgroup_dvd_relIndex_place U v hN`: for an open normal subgroup $U$ of
  $\Gamma$, a finite place $v$ and $N > 0$, there is an open normal $U' \le U$ with
  $N \mid [\mathrm{decomp}_v^{-1}(U) : \mathrm{decomp}_v^{-1}(U')]$.
- `exists_openNormalSubgroup_dvd_relIndex s hN U`: the same at all places of a finite set
  $s$ of finite places at once.
- `exists_index_dvd_card_fibre i s hN`: for an index `i : Index F`, there is an index
  $j \ge i$ with the same places and the same exponent such that, for every $v \in s$, every
  fibre of the map from the local finite quotient of $j$ at $v$ to that of $i$ at $v$
  (`Index.atPlace`) has cardinality divisible by $N$.

## Proofs

- *Preimages.* A continuous injection from a compact space to a Hausdorff space is a closed
  embedding, so $W = f^{-1}(t)$ for an open $t \ni 1$ of $H$. In a profinite group $t$
  contains an open normal subgroup
  (`ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one`).
- *Fibres.* All fibres have the same cardinality (`card_fibre` in [Gerbe](../Gerbe.md)), and
  their sum is $|\Gamma/b| = [\Gamma : a]\,[a : b]$. Cancelling $[\Gamma : a]$ gives the
  claim.
- *One place.* Put $V = \mathrm{decomp}_v^{-1}(U)$, an open normal subgroup of $\Gamma_v$.
  [LocalDegreeGrowth](LocalDegreeGrowth.md) gives an open $W \le V$ with $N \mid [V : W]$.
  The decomposition map is injective (`decomp_injective` in
  [DecompositionSection](DecompositionSection.md)), so the first item gives an open normal
  $U_0$ with $\mathrm{decomp}_v^{-1}(U_0) \subseteq W$. Then $U' = U \cap U_0$ works, by
  multiplicativity of relative indices along
  $\mathrm{decomp}_v^{-1}(U') \le W \le V$.
- *Finitely many places.* Induction on $s$, applying the previous step and then the induction
  hypothesis to the smaller subgroup; relative indices multiply along the chain.
- *Indices.* Take $j$ with subgroup $U'$ from the previous step, the exponent and the places
  of $i$; the fibres have cardinality equal to the relative index by `card_fibre_eq_relIndex`.
