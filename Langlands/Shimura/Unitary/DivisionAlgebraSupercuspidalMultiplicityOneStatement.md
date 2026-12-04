# Multiplicity one for the supercuspidal division class

`Langlands.Shimura.HarrisClozel.DivisionAlgebraSupercuspidalMultiplicityOneStatement` says that
a summand of the canonical quotient `L²` of the units of a central division algebra, with a
supercuspidal Jacquet–Langlands type at a division place, occurs once. The module states it and
does not prove it.

## Statement

Let `F` be a number field and `A` a central division algebra of dimension `(r + 1)²` over `F`
with `IsTwoPlaceDivisionDatum A r v₀ v₁`: `A` is division at the distinct finite places `v₀`,
`v₁`, split at every other finite place and split at infinity. Let `G` be the unit group scheme
of `A`, with `hCST` and `hG` specifying the canonical right action on
`L²(A_G G(F) \ G(𝔸_F))`. Let `T` and `T'` be closed irreducible subrepresentations, with
`IsSupercuspidalDivisionSummand A r v₀ T`: some finite constituent of `T` at `v₀` is the local
Jacquet–Langlands partner of a supercuspidal representation of `GL_{r+1}(F_{v₀})`. If a linear
equivalence `T ≃ T'` that intertwines the actions of `G(𝔸_F)` is an isometry, then `T = T'` as
subrepresentations.

Equivalently, the `T`-isotypic part of the canonical `L²` is `T` itself: the multiplicity of the
isometry class of `T` in the canonical quotient is one. No condition is put on `T'` beyond
closedness and irreducibility; it inherits the class of `T` through the equivalence.

## Sources

Clozel, *Représentations galoisiennes associées aux représentations automorphes autoduales de
GL(n)*, Publ. Math. IHÉS 73 (1991), Théorème 3.3 (ii), printed p. 108 (source
`clozel-1991-selfdual-galois`): the partner on the division algebra has multiplicity one in
`L²(D^×(F) \ D^×(𝔸), ω)`; Clozel derives it from Vignéras's comparison and strong
multiplicity one for the cuspidal spectrum of `GL(n)`. Deligne–Kazhdan–Vignéras,
*Représentations des algèbres centrales simples `p`-adiques*, 1984, §B.1.b–c and §B.1.f, printed
pp. 78–79 and 81 (source `bdkv-1984-representations-local-field`): the trace identity with
multiplicities, multiplicity one on `GL(n)`, and the deduction that the sum on the division side
has one term with multiplicity one. Flath, *A comparison of the automorphic representations of
GL(3) and its twisted forms*, Pacific J. Math. 97 (1981), Lemma 6.5, printed p. 399 (source
`flath-1981-gl3-twisted-forms`). Badulescu, *Global Jacquet–Langlands correspondence,
multiplicity one and classification of automorphic representations*, Invent. Math. 172 (2008),
Theorem 5.1 (b), printed p. 413 (source `badulescu-2008-global-jl`), for all discrete series.

The trace argument counts the summands of a decomposition of `L²` into irreducibles with
prescribed local components, so it uses the trace identity with its normalizations of measures,
not only up to a positive constant.
