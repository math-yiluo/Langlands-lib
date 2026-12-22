# Standard Jacquet modules preserve the Aubert rank

`Langlands.Representation.Aubert.General.RationalJacquetRank`

Let `G` be a connected reductive group over a nonarchimedean local field `k`,
with maximal split torus `i`, generic cocharacter `ν` and simple roots `S`. For a
subset `K ⊆ S` let `P_K = M_K U_K` be the standard parabolic subgroup of
`G(k)`. Let `L_K` be the standard Levi scheme of `K`, with torus
`leviAubertTorus hG i ν K`; its rational points are identified with `M_K` by
`leviRationalPointHomeomorph i ν K`.

A smooth representation `X` of `G(k)` has *rank* `t`
(`rationalAubertRank hG i ν hi hν t X`, the subcategory `Rep(G)_t`) when every
irreducible subquotient of `X` lies in the cuspidal series `𝔈(I)` (Aubert 1995,
Notation 1.6) of a standard Levi `M_I` with `|I| = t`. The main theorem of this
module says that the normalized Jacquet functor `r_{P_K}` preserves rank:

> **`rationalStandardJacquet_rank`.** If `X` has finite length and rank `t`, then
> `Y = r_{P_K}(X)`, pulled back along `leviRationalPointHomeomorph i ν K` to a
> representation of `L_K(k)`, has finite length and rank `t` for the Levi scheme
> `L_K`, the torus `leviAubertTorus hG i ν K` and the same `ν`.

This is the rank bookkeeping behind the compatibility of the Aubert functor with
Jacquet functors in AGIKMS, Theorem B.2.3 (Appendix B, pp. 158–159): on the
rank `t` part the Aubert functor of `G` is computed by a complex whose degrees
are `|I|`, so Jacquet modules have to keep the rank.

## Proof outline

The finite-length part combines `canonicalStandardJacquet_preservesFiniteLength`
and `SmoothRep.pullbackFunctor_preservesFiniteLength`. The rank has three steps.

1. **`rationalAubertRank_inductionJacquet_support`** (on `G`). If `X` has rank
   `t`, every irreducible subquotient of `i_{P_K} r_{P_K} X` lies in a support
   category `Alg({I})` (Aubert 1996, erratum, p. 4687) with `|I| = t`. The proof
   splits `X` into the blocks of `rationalAubertDecomposition`. The functor
   `i_{P_K} r_{P_K}` keeps each block in its support category
   (`rationalSupportCategoryInductionJacquet`). A block whose index has the
   wrong cardinality maps to zero in `X` (`rationalAubertSupport_hom_zero`), so
   its image under `i_{P_K} r_{P_K}` is zero. Two generic lemmas serve this
   step: `SmoothRep.hom_sum_apply`, which evaluates a finite sum of
   intertwiners, and `SmoothRep.map_blockProj_jointlyInjective`, which says that
   after an additive endofunctor the block projections are jointly injective.

2. **`rationalAubertRank_jacquet_series_card`** (on `G`). Suppose `X` has rank
   `t`, `J ⊆ K`, and `τ` is an irreducible subquotient of `r_{P_K} X` that is also
   a subquotient of `i^{M_K}_{M_{K,J}} σ` for an irreducible cuspidal
   representation `σ` of the standard sub-Levi `M_{leviIndex K J}`. Then
   `|J| = t`. Since `i_{P_K} τ ≠ 0` (`nontrivial_normalizedInduction`), it has an
   irreducible subquotient `ξ`, by Renard's existence theorem. By transitivity of
   induction (`standardInduction_stages_subquotient_transitive_of_standardData`),
   `ξ` lies in `𝔈(leviIndex K J)`. By step 1, `ξ` lies in some `Alg({I})` with
   `|I| = t`. The index sets of the two support categories containing `ξ` are
   associated (`exists_isAssociate_of_isInSupportCategory`), so they have the same
   cardinality (`aubertAssociation_card`).

3. **Levi chart** (from `L_K(k)` to `M_K`).
   - `rootSetEquiv` matches, elementwise and by characters, two finite sets of
     simple roots of two tori with the same character lattice that have the same
     character set. `rootSet_leviIndex_map_rootSetEquiv` says this matching
     preserves the character sets of all sub-indices.
   - `leviChart_simple` states that the simple roots of `L_K` have the
     characters of `K`. `leviChart_mem` states that, in the chart, the intrinsic
     standard parabolic, Levi and unipotent subgroups of a simple-root subset
     `S` of `L_K` are the restrictions of the ambient ones of any ambient subset
     with the same characters. Both are read off from
     `standardLeviStandardFamilies`.
   - `leviChart_series` takes a representation `τ` of `L_K(k)` in the cuspidal
     series of `L_K` at `J'`. Let `J` be the image of `J'` in `K` under
     `leviSimpleRootEquivOfEq`. Then the pullback of `τ` to `M_K` is a
     subquotient of `i^{M_K}_{M_{K,J}} σ` for an irreducible cuspidal
     representation `σ` of `M_{leviIndex K J}`. Here `σ` is the transport of the
     inducing representation along the restricted chart. Irreducibility is
     `isIrreducible_comp_continuousMulEquiv_iff`. Cuspidality is
     `isCuspidalFor_pullback_iff`, with the proper sub-indices matched by
     `rootSetEquiv`. The induced representations correspond by
     `GroupTransport.inductionIsoApp`.

The main theorem follows. Given an irreducible subquotient `τ` of `Y`,
`rationalAubertSeries_exists` for `L_K` places it in a cuspidal series at some
`J'`. Step 3 moves this presentation into `M_K`. Step 2, applied to the pullback
of `τ`, which is an irreducible subquotient of `r_{P_K} X`, gives
`|J'| = |J| = t`.

## Sources

- A.-M. Aubert, *Dualité dans le groupe de Grothendieck de la catégorie des
  représentations lisses de longueur finie d'un groupe réductif p-adique*,
  Trans. AMS 347 (1995), Notation 1.6; Erratum, Trans. AMS 348 (1996), p. 4687
  (support categories `Alg({I})`).
- AGIKMS, *Local intertwining relations and co-tempered A-packets of classical
  groups*, arXiv:2410.13504v3, Appendix B, Theorem B.2.3, pp. 158–159.
