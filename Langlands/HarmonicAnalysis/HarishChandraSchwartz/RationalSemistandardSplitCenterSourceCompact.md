# The norm-one part of the split centre of a semistandard Levi lies in the source compact

In Waldspurger, *La formule de Plancherel pour les groupes p-adiques (d'après
Harish-Chandra)*, DOI 10.1017/S1474748003000082, the maximal compact subgroup
`K` of I.1 is the stabilizer of a special vertex of the apartment of the fixed
maximal split torus `A₀`. The measures of I.1 (printed pp. 238 and 240) give the
trace of `K` on each closed algebraic subgroup mass one. In the proof of
Proposition VII.2.1 (printed pp. 317–318), the Fourier inversion on a Levi `M`
along its split centre `A_M` uses the mass of `A_M ∩ M¹`, where `M¹` is the
common kernel of the norm characters of `M`. This module proves the inclusion
`A_M ∩ M¹ ⊂ K` for the semistandard Levi subgroups of the Library and the
source compact `K`. With `SourceMeasure.splitCenterSourceHaar_normKernel`
(module `RationalSemistandardSplitCenterSourceHaar`), this gives
`A_M ∩ M¹` mass one. Registered source: `waldspurger-2003-plancherel`, SHA256
`4b6a6162cd0b3863703fb2f65d1698f926caf813114917f2084c16e38f2e30f7`.

The source does not state the inclusion separately. In the case `M = G` of
the proof of VII.2.1 (printed pp. 317–318), it restricts the central
characters to `A_G ∩ K` and applies Fourier inversion "compte tenu des
définitions de nos mesures". The argument here is the standard one: `A_M` centralizes `A₀`, so `A_M ∩ M¹` is a compact subgroup of
the centralizer `Z = Z_G(A₀)`. A compact subgroup of `Z(F)` lies in the norm
kernel `Z(F)¹`. The group `Z(F)¹` acts trivially on the apartment and lies in
`G(F)¹`, so it fixes the special vertex and lies in `K`.

All declarations are in the namespace
`Langlands.HarishChandraSchwartz.RationalSemistandard.SourceMeasure`. Fix a
maximal split torus `i : S → G`, a semistandard spectral index `p` with
literal Levi `levi p ⊂ G(F)`, a Levi model `m` of `p` with inclusion
`m.inclusion : M → G`, and a split component `s : T → M` of the model with
`IsSplitComponent s`. Write `A_M` for `m.splitCenter s`.

## The split centre centralizes the torus

`map_mem_centralizerPoints m s hs y`: for every rational point `y` of `T`, the
image of `s(y)` in `G(F)` lies in `centralizerPoints i`, the points of `G(F)`
that centralize `i`.

Proof. The torus `i` factors through the Levi model as
`semistandardLeviSplitTorus p m.represents` (`semistandardLeviSplitTorus_comp`).
The point `s(y)` is central in `M` (the field `isCentral` of the central split
torus `s`), so it centralizes this factorization at the base
(`torusCentralizer`). `mem_torusCentralizer_comp` carries this through
`m.inclusion`, and `torusCentralizer_carrier_base` identifies the base points
of the torus centralizer with `centralizerPoints i`.

## The inclusion

`mem_sourceCompact_of_mem_splitCenter m s hs hK c hc hn`. Let `K` be a subgroup
of `G(F)` with `IsSourceCompactAt i K`: `K` is the norm-one stabilizer
`D.specialCompactSubgroup x` of a special vertex `x` of an `ω`-compatible
apartment `D` of `i` (`WaldspurgerSourceNormalization.IsSourceCompactAt`).
Then every `c ∈ levi p` with `c ∈ A_M` and `c ∈ commonNormKernel
m.normCharacters` satisfies `(c : G(F)) ∈ K`.

Proof. Unfold `IsSourceCompactAt` to a centralizer datum `C` (the centralizer
`Z = C.Z` of `i` with closed inclusion `C.j : Z → G` representing the torus
centralizer), the apartment data `D`, the vertex `x` and the compatibility
`hD : D.IsOmegaCompatible C`. Write `c` as the image of `s(y)` for a rational
point `y` of `T`.

1. *`c` lies in `M(F)¹`.* The membership `hn` is stated for the norm
   characters of the literal Levi. It is transported to the norm characters
   `rationalNormCharacters` of the model through `m.pointHomeomorph`.
2. *A compact subgroup.* Let `H ⊂ G(F)` be the image under `m.inclusion` of the
   intersection of the range of `s` with the norm kernel of `M(F)`. It is
   compact: the intersection is compact (`isCompact_splitComponent_inf_commonNormKernel`,
   `A_M(F) ∩ M(F)¹` for a reductive group and a split component), and the map
   on rational points is continuous (`continuous_rationalPointMap`).
3. *`c` comes from `Z(F)`.* By `map_mem_centralizerPoints`, `c` centralizes
   `i`. Since `C.j` represents the torus centralizer, `c = C.j(z)` for a
   rational point `z` of `Z`.
4. *`z` lies in `Z(F)¹`.* `z` lies in the preimage of `H` under `C.j`, by
   steps 1 and 2. That preimage lies in the norm kernel
   `rationalCommonNormKernel C.Z`, since `H` is compact and `C.j` is a closed
   immersion (`RenardCartan.compact_comap_le_normKernel`).
5. *`c` lies in `K`.* `KPApartmentData.IsOmegaCompatible.map_mem_compactStabilizer`
   gives `C.j(z) ∈ D.compactStabilizer (D.apartmentMap x)`. This group is
   `D.specialCompactSubgroup x = K` by definition.

## Scope

The module proves the inclusion `A_M ∩ M¹ ⊂ K` for the source compact. It does
not compute any measure, and it does not use the remaining properties of the
source compact (`IsCompactOpenMaximal`, that the vertex is special).
