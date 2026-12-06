# A generic cocharacter adapted to a Galois-compatible pinning

Lean module: `Langlands.GroupScheme.Rational.CompatiblePinningSimpleRestriction`, namespace
`Langlands.GroupScheme.GaloisCompatiblePinningData`.

## Setting

`D : GaloisCompatiblePinningData k K G` is a pinning of `G_K`, for a field extension `K/k`,
compatible with the Galois action. Its torus `T` is defined over `k`, and its base consists of
simple roots, permuted by `Aut(K/k)` through `D.action`. `t : S → T` is a split torus.
Restriction of characters from `T_K` to `S_K` is written `D.restrictMap t ≫ _`. The Galois
translate lemma assumes `K/k` finite. The two descent results, `exists_adaptedCocharacter` and
`exists_genericCocharacter_simple_restrict`, assume `K/k` finite Galois
(`[FiniteDimensional k K] [IsGalois k K]`), because they descend a Galois orbit sum to `k`.

The module constructs a specific generic cocharacter of `S`: the descended Galois orbit sum of
`2ρ^∨`, the sum of the positive coroots of the pinning. A root `r` restricting to `a_K` pairs
with it to `|Aut(K/k)| · 2 · ht(r)`, so its positive system is compatible with the base of the
pinning. This cocharacter and its height formula are the module's own construction. The
conclusion, that every simple relative root is the restriction of a simple root of the pinning,
is the comparison of compatible simple bases in Borel–Tits, *Groupes réductifs* (1965),
Proposition 6.8. The setting of a quasi-split group with a Galois-compatible pinning is that of
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), §2.6(b).

## Declarations

- `doubleRhoCheckK`: the sum `2ρ^∨` of the positive coroots of the pinning
  (`IntegralWeylVector.positiveRootSum` of the flipped root datum and base), moved to `T_K`.
- `latticePairing_root_doubleRhoCheckK_simple a`: every simple root pairs to `2` with `2ρ^∨`
  (`pairing_positiveRootSum_simple`).
- `latticePairing_galois_root_doubleRhoCheckK σ r`: every Galois translate of a transported
  root `r` pairs with `2ρ^∨` to `2 · ht(r)`. Write `r` as an integer combination of simple
  roots. The Galois action permutes the simple roots (`D.action_root`), and each simple root
  pairs to `2`.
- `exists_adaptedCocharacter t hlarge`: let `K/k` be finite Galois, and `t` the largest split
  subtorus of `T`. There is a
  cocharacter `ξ` of `S` with `⟨a, ξ⟩ = |Aut(K/k)| · 2 · ht(r)` whenever the root `r`
  restricts to `a_K`.
  - The cocharacter `ξ` is the descended Galois orbit sum
    `CocharacterAveraging.descendedOrbitSum` of `2ρ^∨`, factored through `t` by the
    largest-subtorus property.
  - The pairing is computed over `K` (`latticePairing_baseChange`,
    `baseChange_descendedOrbitSum`) as a sum over `Aut(K/k)` of the previous lemma.
- `exists_genericCocharacter_simple_restrict t hS hT hmax hjc hcent`: let `K/k` be finite
  Galois, and `t ≫ D.inclusion` a maximal split torus whose centralizer is the closed torus of
  the pinning. There is a generic
  cocharacter `ξ` of `S` all of whose simple relative roots are restrictions of simple roots of
  the pinning.
  - Every relative root lifts to a root of the pinning
    (`mem_roots_iff_exists_splittingField_restriction`), and heights of roots are nonzero. So
    `ξ` from the previous lemma is generic, and positivity for `ξ` is positivity of the height.
  - Let `b` be simple for `ξ`, lifted to a positive root `r` that is not simple. Then
    `r = m + j` with `j` simple and `m` a root of positive height
    (`exists_mem_support_pos_pairingIn`, `root_sub_root_mem_of_pairingIn_pos`).
  - The restrictions of `m` and `j` are positive relative roots
    (`exists_relativeRoot_restrict`) with sum `b`. This contradicts simplicity of `b`.
