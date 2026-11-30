# Cocycle vanishing for split-line centralizers in quasi-split E₇

`numberFieldTotallyComplexTypeE7SplitLineCentralizerVanishing` proves
`NumberFieldTotallyComplexTypeE7SplitLineCentralizerVanishingStatement` in every universe.
It trivializes each cocycle of the supplied centralizer on the finite Galois field cover
where the cocycle is given.

`quasiSplitTypeE7Splitting` supplies a split maximal torus in the ambient group. Choose
a pinning there and transport the supplied E₇ numbering from the actual Tits index by
`TitsIndexData.exists_cartanEquiv_of_splitPinning`. Represent the derived subgroup of
the given centralizer using `derivedSubgroupRepresentability`. The theorem
`splitLineCentralizerCartanFace` gives a split maximal torus of the connected reductive
centralizer and a split pinning of its simply connected derived group. Its simple-root
embedding in the ambient pinning preserves the ordered Cartan entries and misses at
least one vertex. Composing with the ambient numbering gives the proper embedding in
`CartanMatrix.E 7`.

`numberFieldSplitTypeE7CartanFaceVanishingReduction` applies the type A and D Hasse
kernels and inner quasi-split E₆ vanishing to the factors of this derived group. The
required inner quasi-split E₆ result is a special case of
`numberFieldTotallyComplexTypeE6Vanishing`, which assumes neither that the group is
quasi-split nor that its star action is trivial. Finally,
`splitReductiveCocycleDerivedReduction` trivializes the cocycle in the split cocenter,
lifts that cochain through the split maximal torus and uses derived-group vanishing
on the same cover.

The proof formalizes the final cohomology step in Proposition 6.22, printed p. 378
(PDF p. 388), of V. Platonov and A. Rapinchuk, *Algebraic Groups and Number Theory*
(1994). It applies the split cocenter argument to a supplied split-line centralizer.
