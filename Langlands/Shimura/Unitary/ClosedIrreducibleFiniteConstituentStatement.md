# Uniqueness of the local constituents of a closed irreducible summand of `L²`

Module `Langlands.Shimura.Unitary.ClosedIrreducibleFiniteConstituentStatement`, namespace
`Langlands.Shimura.HarrisClozel`.

## Statement

`ClosedIrreducibleFiniteConstituentUniquenessStatement F G` is the following proposition, for a
number field `F` and a group scheme `G` over `Spec F` that is affine and locally of finite
type (the instances under which the Library defines the canonical `L²`).

For every proof `hCST` of the Library hypothesis `CentralSplitTorusCharacterStatement` and every
proof `hG` that `G` is connected reductive, let `[G] = (A_G G(F))\G(𝔸_F)`
(`Langlands.Global.RestrictionSplitCentre.CanonicalQuotient F G`, a left coset space), where
`A_G` is the image in `G(𝔸_F)` of the positive real points of the chosen split component of
`Res_{F/ℚ} G`, and let `L²([G])` be the `L²` space of `[G]` for the canonical measure
`canonicalMeasure F G`, with `G(𝔸_F)` acting by right translation
(`Langlands.Global.RestrictionSplitCentre.canonicalL2RightAction F G hCST hG`). This is not the
`L²` of the full rational quotient `G(F)\G(𝔸_F)` when `A_G` is nontrivial: for `F = ℚ` and
`G = 𝔾ₘ` the idèle `(2, 1, 1, …)` lies in `A_G` but not in `G(ℚ)`. For every
subrepresentation `T` of it that is closed and irreducible (`IsClosedIrreducible T`: `T ≠ 0`,
`T` is closed, and every closed subrepresentation contained in `T` is `0` or `T`), every finite
place `v` of `F`, and every two complex representations `τ` on `X` and `τ'` on `X'` of
`G(F_v) = PlaceGroupPoints F G (.inr v)` that are finite constituents of `T` at `v`, there is an
isomorphism of representations `τ ≅ τ'` (`Nonempty (τ.Equiv τ')`).

Here `IsFiniteConstituent T.toRepresentation v X τ` (module
`Langlands.Shimura.Unitary.HarrisClozelInvolutionStabilityStatement`) means: `τ` is
irreducible, admissible in Casselman's sense (`Langlands.IsAdmissible`: smooth, with
finite-dimensional fixed vectors under every open subgroup), and there is an injective
`ℂ`-linear map `X → T` intertwining `τ` with the restriction of `T` to `G(F_v)` along
`AdelicGroupPoints.ofPlace F G (.inr v)`. The map is not assumed continuous, and no topology is
put on `X`.

## Origin

For an irreducible unitary representation `T = ⊗'_w T_w` of the adelic group, the restriction
to `G(F_v)` is a multiple of the local component `T_v`; so `T_v` is the only irreducible
admissible representation of `G(F_v)` that embeds into `T`. Clozel uses the local components
of such summands in this sense (*Représentations galoisiennes associées aux représentations
automorphes autoduales de `GL(n)`*, Publ. Math. IHÉS 73 (1991), §5, printed pp. 135 and 140:
"toute composante non ramifiée `T_v` de `T`"). The proposition is the form of this uniqueness
that the Library's finite-constituent predicate needs: the descent of Clozel (Proposition 4.11,
`ClozelUnitaryDescentStatement`) supplies one finite constituent of the unitary summand at almost
every prime, and an argument that produces another one by restriction from the similitude
group needs the two to agree.

## Why it holds

The following argument avoids the tensor product factorization and the theorem that reductive
`p`-adic groups are of type I. Let `K ⊆ G(F_v)` be a compact open subgroup fixing a nonzero
vector of `τ` and of `τ'`, `f : X → T` and `f' : X' → T` the injective intertwining maps, and
`T^K = e_K T` the closed subspace of `K`-fixed vectors, where `e_K` is the orthogonal projection
given by averaging over `K`. The Hecke algebra
`H_K` of `K`-bi-invariant compactly supported functions on `G(F_v)` acts on `T^K` by bounded
operators, closed under adjoints, and commuting with `G(𝔸_F^v)`. The images `V = f(X^K)` and
`V' = f'(X'^K)` are nonzero finite-dimensional `H_K`-submodules of `T^K`, simple because `τ` and
`τ'` are irreducible. The closure `Z` of the sum of all `H_K`-submodules of `T^K` isomorphic to
`V` is stable under `H_K` and `G(𝔸_F^v)`; for `g = g_v g^v` the vector `e_K g z` lies in
`H_K · G(𝔸_F^v) · Z = Z` for `z ∈ Z`, so the closed `G(𝔸_F)`-span `W` of `Z` satisfies
`W^K ⊆ Z`, and `W = T` by irreducibility. Hence `V' ⊆ T^K = Z`; the orthogonal projection onto
`V'` commutes with `H_K` and is nonzero on some copy of `V`, which gives `V ≅ V'` as
`H_K`-modules. An irreducible smooth representation with nonzero `K`-fixed vectors is determined
by its `H_K`-module of `K`-fixed vectors, so `τ ≅ τ'`.

The module states the proposition and does not prove it.
