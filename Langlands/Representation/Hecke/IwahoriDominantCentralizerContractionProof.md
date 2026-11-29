# Dominant centralizer contraction from the minimal Iwahori basis

`Langlands.Hecke.iwahoriDominantCentralizerContraction` proves
`IwahoriDominantCentralizerContractionStatement`. The proof extends the
Levi normalization and radical contraction clauses of Renard V.5.2(ii)
from the uniformizer section to the whole dominant centralizer, when the
split torus supplies the full valuation image.
[Statement and source](IwahoriDominantCentralizerContractionStatement.md)

The proof does not use the genericity hypothesis on `ν`. Genericity
only identifies the empty-index groups `standardLeviPoints B.i ν ∅`,
`standardUnipotentPoints B.i ν ∅` and
`standardOppositeUnipotentPoints B.i ν ∅` with the Levi and radicals of
the minimal standard parabolic and its opposite. Of the clauses of
`StandardParabolicBasisMember`, only the Levi normalization on the
lattice `standardComponentCA` and the weak contraction on the chamber
`standardComponentCAplus` are used.

Write `s : S → Z` and `j : Z → G` for the maps in the building datum and
`v` for the rational character valuation of `Z(F)`. Fix a dominant
`t ∈ Z(F)`.

1. Since `splitValuationImage B.centralizer.s = ⊤`, there is
   `p ∈ S(F)` with `v(s(p)) = v(t)`.
2. The uniformizer lattice section (`isUniformizerLatticeSection`, for
   the split torus `S`) gives a cocharacter `c` such that `p` and the
   uniformizer value `uniformizerSection B.S c` differ by a point of the
   norm kernel of `S(F)`. The map `s` sends that norm kernel into the
   norm kernel of `Z(F)`, which is the kernel of `v`. So the image `z` of
   the uniformizer value in `Z(F)` satisfies `v(z) = v(t)`.
3. Consequently `u = z⁻¹ t` lies in the norm kernel of `Z(F)`.
   Dominance depends only on `v`
   (`dominantCentralizer_mem_iff_of_characterValuation_eq`), so `z` is
   dominant. By `uniformizerSection_mem_dominant_iff`, `c` pairs
   nonnegatively with every positive relative root.
4. The composite `S → Z → G` is the torus inclusion, so `j(z)` is the
   uniformizer power of `c` in `G(F)`.
   `uniformizerPowers_mem_standardComponentChambers`, applied with the
   empty index set and the compatible split component of the
   hypothesis, puts `j(z)` in both `standardComponentCA` and
   `standardComponentCAplus`. The basis member therefore gives the Levi
   normalization and both radical inclusions at `j(z)`.
5. The building action (`IsOmegaCompatible.map_mem_compactStabilizer`)
   puts `j(u)` in `B.apartment.specialCompactSubgroup x`, which
   normalizes `K` by hypothesis. The point `j(u)` lies in the torus
   centralizer, which is contained in the empty-index Levi for both `ν`
   and `-ν` (`torusCentralizer_le_standardLevi`). Hence `j(u)` normalizes
   the Levi, and by
   `standardLeviPoints_le_normalizer_standardUnipotentPoints` both
   radicals. It then normalizes the intersection of `K` with each of the
   three groups.
6. Conjugation by `j(t) = j(z) j(u)` is conjugation by `j(u)`, which
   preserves each intersection, followed by conjugation by `j(z)`. This
   gives the forward contraction and the Levi normalization at `j(t)`.
   For the opposite radical, `j(t)⁻¹ = j(u)⁻¹ j(z)⁻¹`. Conjugation by
   `j(z)⁻¹` maps `K ∩ N̄` into itself, and conjugation by `j(u)⁻¹`
   preserves `K ∩ N̄`.

The two conjunctions of the conclusion, `WeakChamberContraction` and
`LeviIntersectionNormalization` on the image under `j` of
`parahoricDominantSet B ν`, follow from these three facts at each point.
