# A common finite level from local levels in `L²([G])`

Module `Langlands.Global.AdelicL2CommonLevel`.

Let `G` be a connected reductive group over a number field `F`, `L²([G])` the space
`Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure F G)` and
`R = RestrictionSplitCentre.canonicalL2RightAction F G centralSplitTorusCharacter hG` the right
regular representation of `G(𝔸)` on it. The module proves that local levels at every finite place,
uniform over a set `𝒯` of irreducible closed invariant subspaces, assemble into one open level in
`G(𝔸_f)` (`exists_commonLevel`).

| Declaration | Kind | Source |
| --- | --- | --- |
| `AdelicGroupPoints.atPlace_inl_ofFinite` | theorem (proved) | internal |
| `AdelicGroupPoints.ofFinite_finite_of_atPlace_inl` | theorem (proved) | internal |
| `AdelicGroupPoints.evaluation_atPlace_ofFinite` | theorem (proved) | internal |
| `AdelicGroupPoints.finiteLocalImage` | definition | internal |
| `AdelicGroupPoints.isCompact_finiteLocalImage` | theorem (proved) | internal |
| `AdelicGroupPoints.isUniformlyIntegral_of_le_finiteLocalImage` | theorem (proved) | internal |
| `exists_fixed_openSubgroup` | theorem (proved) | internal, from Getz–Hahn Lemma 5.3.7 |
| `exists_commonLevel` | theorem (proved) | internal |

All names are in the namespace `Langlands.Global`.

## Notation

`AdelicGroupPoints F G` is `G(𝔸_F)`, `FiniteAdelicGroupPoints F G` is `G(𝔸_{F,f})` and
`PlaceGroupPoints F G i` is `G(F_i)` for a place `i : Place F` (`.inl w` archimedean, `.inr v`
finite). `atPlace F G i : G(𝔸_F) → G(F_i)` is the component at `i`, `finite F G` the finite
part, `ofFinite F G : G(𝔸_{F,f}) → G(𝔸_F)` the inclusion with archimedean components `1`, and
`ofPlace F G i : G(F_i) → G(𝔸_F)` the inclusion at `i` with components `1` elsewhere.
`Langlands.Analysis.IsIrreducibleSubrepresentation R T` says that `T` is a nonzero closed
`R`-invariant subspace whose only closed `R`-invariant subspaces are `0` and `T`.

## Statements

Section `AdelicGroupPoints` (for affine `G`):

- `atPlace_inl_ofFinite b w`: `atPlace (.inl w) (ofFinite b) = 1`.
- `ofFinite_finite_of_atPlace_inl hg`: if every archimedean component of `g ∈ G(𝔸_F)` is `1`,
  then `ofFinite (finite g) = g` (comparison of all components, `ext_atPlace`).
- `evaluation_atPlace_ofFinite b v a`: for a regular function `a` on `G`, the value of `a` at the
  component at `v` of `ofFinite b` is the `v`-component of the finite adelic value `a(b)`.
- `finiteLocalImage C v` is the image of a subgroup `C ≤ G(𝔸_{F,f})` under
  `b ↦ atPlace (.inr v) (ofFinite b)`; `isCompact_finiteLocalImage`: it is compact if `C` is.
- `isUniformlyIntegral_of_le_finiteLocalImage hC hK`: if `C` is compact and `K i ≤ G(F_i)` are
  subgroups with `K (.inr v) ≤ finiteLocalImage C v` for every finite `v`, then the family `K` is
  uniformly integral (`IsUniformlyIntegral F G K`, in `Langlands.Global.AdelicGroupLocalPoints`):
  for every regular function `a`, at almost every finite place `v`, `a` takes integral values on
  `K (.inr v)`.

Section `CommonLevel` (for `hG : IsConnectedReductive G`):

- `exists_fixed_openSubgroup hG hT`: an irreducible `T` has a nonzero vector fixed by
  `R (ofFinite b)` for all `b` in some open subgroup `W ≤ G(𝔸_{F,f})`.
- `exists_commonLevel hG 𝒯 hirr Ω U hU hloc`: let `𝒯` be a set of irreducible subspaces, `Ω` a
  finite set of finite places and `U v ≤ G(F_v)` subgroups, open for `v ∈ Ω`. Suppose (`hloc`)
  that for every `T ∈ 𝒯`, every finite place `v` and every compact subgroup `H ≤ G(F_v)` with
  `H ≤ U v` when `v ∈ Ω`, some nonzero `x ∈ T` satisfies `R (ofPlace (.inr v) b) x = x` for all
  `b ∈ H`. Then there is an open subgroup `L ≤ G(𝔸_{F,f})` such that every `T ∈ 𝒯` has a nonzero
  vector fixed by `R (ofFinite b)` for all `b ∈ L`.

## Proofs

*`isUniformlyIntegral_of_le_finiteLocalImage`.* Fix `a`. For a finite set `S` of finite places
let `N S` be the set of `c ∈ G(𝔸_{F,f})` such that the finite adele `a(c)` is integral at every
`v ∉ S`; it is open (preimage under the continuous evaluation of an open set of the restricted
product). Every finite adele is integral at almost every place, so the `N S` cover `C`; they are
directed, and `C` is compact, so `C ⊆ N S` for one `S`. For `v ∉ S` and `k ∈ K (.inr v)`, write
`k = atPlace (.inr v) (ofFinite c)` with `c ∈ C`; by `evaluation_atPlace_ofFinite`, `a(k)` is the
`v`-component of `a(c)`, which is integral.

*`exists_fixed_openSubgroup`.* Pick a nonzero `φ ∈ T`. By `mem_closure_finiteLevel`
(`Langlands.Global.AdelicL2FiniteVectorDensity`, after Getz–Hahn Lemma 5.3.7), `φ` is in the
closure of the vectors of `T` fixed by some open subgroup of `G(𝔸_{F,f})`. If all such vectors
were `0`, that closure would be `{0}` and `φ = 0`.

*`exists_commonLevel`.*

1. *The level.* Let `C` be the compact open subgroup
   `FiniteAdelicGroupPoints.compactOpenSubgroup F G` of `G(𝔸_{F,f})`. Put `K (.inl w) = 1`,
   `K (.inr v) = finiteLocalImage C v ⊓ U v` for `v ∈ Ω` and `K (.inr v) = finiteLocalImage C v`
   for finite `v ∉ Ω`. Each `K i` is compact (for `v ∈ Ω`: a compact set meets the closed open
   subgroup `U v`), and the family is uniformly integral by
   `isUniformlyIntegral_of_le_finiteLocalImage`. The subgroup `Lt ≤ G(𝔸_F)` of the points whose
   components lie in `K i` for all `i` (`CoordinateCompactAssembly.coordinateSubgroup`) is compact,
   by `IsUniformlyIntegral.compactProductLift` and
   `CoordinateCompactAssembly.CompactProductLift.isCompact_coordinateSubgroup`. Its points have trivial archimedean
   components. Let `L` be the preimage of `Lt` under `ofFinite`.
2. *`L` is open.* `L` contains the open neighbourhood of `1` formed by the `b ∈ C` whose components
   at the places of `Ω` lie in `U v`: their components at `v ∉ Ω` lie in `finiteLocalImage C v` by
   definition, and their archimedean components are `1` (`atPlace_inl_ofFinite`). An open
   neighbourhood of `1` in a subgroup makes it open (`Subgroup.isOpen_of_mem_nhds`).
3. *Base step.* For a finite set `S` of finite places let `A S` be the set of points of `Lt` with
   trivial components at the places of `S`. For `T ∈ 𝒯`, `exists_fixed_openSubgroup` gives an
   open `W ≤ G(𝔸_{F,f})` and a nonzero `x ∈ T` fixed by `R (ofFinite W)`. The closed sets
   `t S = {g | atPlace (.inr v) g = 1 for v ∈ S} ∩ {g | finite g ∉ W}` are directed downwards, and
   their intersection meets `Lt` in no point: such a point would have all components trivial, so
   would be `1`, whose finite part lies in `W`. By compactness of `Lt`
   (`IsCompact.elim_directed_family_closed`) some `t S` is disjoint from `Lt`, so every `g ∈ A S`
   has `finite g ∈ W`; as `g = ofFinite (finite g)` (`ofFinite_finite_of_atPlace_inl`), `x` is
   fixed by `R g`.
4. *Removing one place.* Let `v ∉ S` and let `x ∈ T` be nonzero and fixed by `R (A (insert v S))`.
   The hypothesis `hloc` for the compact subgroup `K (.inr v)` (contained in `U v` when `v ∈ Ω`)
   gives a nonzero `y ∈ T` fixed by `R (ofPlace (.inr v) b)` for `b ∈ K (.inr v)`. The points with
   trivial component at `v` commute with `ofPlace (.inr v)` of any point, and every `g` is the
   product `(g · ofPlace(g_v)⁻¹) · ofPlace(g_v)` of two such points (`g_v` its component at `v`).
   `Langlands.Analysis.exists_fixed_of_commuting` (module
   `Langlands.Representation.Unitary.CommutingFixedVector`; `R` preserves the inner product by
   `RestrictionSplitCentre.inner_canonicalL2RightAction`) gives a nonzero `z ∈ T` fixed by
   `R (A (insert v S))` and by `R (ofPlace (.inr v) (K (.inr v)))`. Then `z` is fixed by `R g` for
   every `g ∈ A S`: `g_v ∈ K (.inr v)`, `ofPlace(g_v) ∈ Lt`, and `g · ofPlace(g_v)⁻¹ ∈ A (insert v S)`.
5. *Conclusion.* Induction on `S` (`Finset.induction_on`) with steps 3 and 4 gives, for each
   `T ∈ 𝒯`, a nonzero `x ∈ T` fixed by `R (A ∅) = R Lt`, hence by `R (ofFinite b)` for `b ∈ L`.

## Provenance

The results are internal to the Library. They carry out the passage from fixed vectors under
local subgroups to a fixed vector under a compact open subgroup of `G(𝔸_{F,f})` that the
factorization of irreducible representations as restricted tensor products provides in the
literature, without using that factorization: the density of finite-level vectors
(`mem_closure_finiteLevel`, after J. R. Getz and H. Hahn, *An introduction to automorphic
representations*, 2024, registered as `getz-hahn-2024-automorphic-representations`, Lemma 5.3.7,
p.141) reduces the problem to finitely many places, and the commuting fixed vector lemma treats
them one at a time.
