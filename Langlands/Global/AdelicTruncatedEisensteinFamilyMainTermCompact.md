# A maximal compact subgroup for the truncated Eisenstein families

The module `Langlands.Global.AdelicTruncatedEisensteinFamilyMainTermCompact` constructs a single
maximal compact subgroup `K` of `G(𝔸_F)` that has every property of `K` used in the splitting of
the main term of Lapid's asymptotic formula. Lapid, *On Arthur's asymptotic inner product formula
of truncated Eisenstein series*, Clay Math. Proc. 13 (2011), §2 (printed p.311), fixes "a maximal
compact `K` of `G(𝔸)` which is in good position with respect to `M_0`". In the Library this
condition is spelled out as a list of separate properties, and the module shows that one `K` has
all of them at once.

## Notation

Let `G` be connected reductive over the number field `F`, `i : T → G` a maximal split torus and
`ν` a generic cocharacter. `Δ_0` is the set of simple relative roots, and for `S ⊆ Δ_0` the
group `P_S = Standard.parabolicScheme i ν S` is the standard parabolic with Levi
`Standard.leviScheme i ν S`. In particular `P_0 = P_∅` is the standard minimal parabolic.
`𝓕 = StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν` is the canonical standard
parabolic family. Its parabolic, Levi and inclusion maps at an index `J` are, by definition,
the standard ones for the subset `J ⊆ Δ_0`.

- `IsMaximalCompactSubgroup F G K`: `K` is compact and no strictly larger subgroup of `G(𝔸_F)`
  is compact.
- `IsIwasawaCompact p K` for `p : P → G`: `K` is compact and `P(𝔸_F) K = G(𝔸_F)`.
- `IsPositiveTorusCompatible F G T i ν T₀ j K`: every element of `K` that lies in `P_0(𝔸_F)`
  commutes with the positive torus of the Siegel setup given by `j : T₀ → T`.

## Results

- `isIwasawaCompact_standardIndex`: if `P_0(𝔸_F) K = G(𝔸_F)` and `K` is compact, then
  `P_S(𝔸_F) K = G(𝔸_F)` for every `S ⊆ Δ_0` (indexed by `ArthurTruncation.StandardIndex`).
  `standardParabolicOrder` gives `P_0 ⊆ P_S`. The inclusion is realized as a morphism of
  represented subgroups (`SubgroupFunctor.IsRepresentedBy.inclusionHom`), and
  `IsIwasawaCompact.of_comp` transfers the Iwasawa decomposition from `P_0` to `P_S`.
- `exists_mainTermSplittingCompact`: there is a subgroup `K` of `G(𝔸_F)` such that
  1. `K` is a maximal compact subgroup;
  2. `P_0(𝔸_F) K = G(𝔸_F)`;
  3. `P_S(𝔸_F) K = G(𝔸_F)` for every `S ⊆ Δ_0`;
  4. `K` is positive-torus compatible for every Siegel setup `j : T₀ → T` of `T`, `i`, `ν`;
  5. for every standard index `J` of `𝓕`, the inverse image of `K` under `M_J(𝔸_F) → G(𝔸_F)`
     is a maximal compact subgroup of `M_J(𝔸_F)`.

  The proof follows `StandardParabolicFamily.referenceIwasawaCompact`. At each archimedean place
  one takes a compact that is a standard Levi compact for `𝓕` and a Levi-compatible Iwasawa
  compact for `P_0` (`InfinitePlaceGroupPoints.exists_standardLeviCompatibleCompact`). At each
  finite place one takes a standard Levi compact from the Bruhat–Tits theory
  (`FinitePlaceGroupPoints.finitePlaceStandardLeviCompactReduction`, with the Library's
  `bruhatTitsAvailabilityReduction`). The local compacts are patched to agree with a fixed
  integral family at almost all places (`patchFamily`), and `K` is their restricted product
  (`coordinateSubgroup`). Then `standardLeviCompact_of_coordinateFamily` gives properties 1, 2
  and 5, and `isIwasawaCompact_standardIndex` gives property 3. Property 4 is
  `isPositiveTorusCompatible_coordinateSubgroup`, applied to the archimedean Levi compatibility.
  Because the family's minimal index is `∅` and its groups are the standard ones, that
  compatibility is already stated for `P_0` and its Levi.

## Use

The first four properties are those of the compact subgroup in the main-term splitting
statement `LocalTruncatedEisensteinFamilyMainTermSplittingStatement` and in
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`. The fifth property is the maximality
of `K ∩ M_J(𝔸_F)` in the standard Levis. Statements about Eisenstein series and constant terms
along standard parabolics assume it for the compact subgroup.
