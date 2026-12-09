# Cartan subgroups in split rank at most one

`Langlands.RealReductive.CartanSubgroupRankOneStatement` specializes
`CartanSubgroupStatement` to groups satisfying `R.HasSplitRankAtMostOne`.
This means that every θ-stable Cartan subalgebra `𝔥` has
`dim(𝔥 ∩ 𝔭) - dim(𝔞_G) ≤ 1`, where `𝔞_G` is the Lie algebra of the split
component. The connected real points hypothesis and the conclusions of S14.1
are those of `CartanSubgroupStatement`.

The conclusions concern conjugacy to θ-stable Cartans and finiteness of
conjugacy classes, the compact and split factors of a θ-stable Cartan
subgroup, the Cartan subgroup and centralizer of a regular element, and
the finiteness of the Weyl groups.

The specialization is derived from the Cartan structure in Wallach,
*Real Reductive Groups I* (1988), §2.3, printed pp. 56–59, and §§2.4.3–2.4.4,
printed pp. 62–63. Source `wallach-1988-real-reductive-groups-i`, SHA-256
`c021af2481d3ab479ab1cca0ae66e3e077fcfdec11b77df02b4b91cd31ba8dc9`.
