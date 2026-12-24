# Proof of the graded associated cocharacter statement

The module `Langlands.Endoscopy.Weighted.GradedAssociatedCocharacterProof` proves
`GradedAssociatedCocharacterStatement` of the module
`Langlands.Endoscopy.Weighted.GradedAssociatedCocharacter` as the theorem
`Langlands.Endoscopy.Weighted.GradedNilpotent.gradedAssociatedCocharacter`. The axioms used are
`propext`, `Classical.choice` and `Quot.sound`.

Its statement: let `k` be a finite field of characteristic `p`, `G` a connected reductive group
over `k` of absolute rank at most `N` with `WaldspurgerGood N p`, `a` an action of `μ_m` on `G`
with `m` prime to `p`, `j : C ⟶ G` a closed subgroup representing the fixed points of `a`, and
`G₀` the identity component of `C`, with `ι : G₀ ⟶ G`. For every nilpotent `X` in the grade `r`
there is a cocharacter `χ : 𝔾_m ⟶ G₀` such that `X` has weight `2` for `χ ≫ ι`, and for every
`i ≥ 1` every `y` in the grade `r` of `χ ≫ ι`-weight `i + 2` is `⁅dι z, X⁆` for some
`z ∈ Lie(G₀)` of `χ`-weight `i`.

## The implication

The module first proves `gradedAssociatedCocharacter_of_centralizer_ambient`:

`FixedNegativeCentralizerCocharacterStatement → AmbientBracketSurjectivityStatement →
GradedAssociatedCocharacterStatement`.

The first hypothesis is the proposition of the module
`Langlands.Endoscopy.Weighted.FixedNegativeCentralizerCocharacter`. Under the hypotheses of the
target, it gives a cocharacter `χ` of `G₀` such that, for `ν = χ ≫ ι`, `X` has `ν`-weight `2`
and no nonzero vector of negative `ν`-weight commutes with `X`. The second is the proposition
of the module `Langlands.Endoscopy.Weighted.AmbientBracketSurjectivity`. Under these two
properties it says that `ad X` maps `Lie(G)` onto every weight space of weight `i + 2` with
`i ≥ 1`.

Proof: let the data of the target be given. A connected reductive group is smooth
(`IsConnectedReductive.smooth`). The first hypothesis gives `χ` with `X` of weight `2` for `ν`,
which is the first conclusion, together with the centralizer condition. Take `i ≥ 1` and `y` in
the grade `r` of weight `i + 2`. The second hypothesis, applied to `ν`, gives some
`z ∈ Lie(G)(k)` with `⁅z, X⁆ = y`. `grade_bracket_lift` of the module
`Langlands.Endoscopy.Weighted.GradeBracketLift` turns this ambient solution into one with
`z = dι z'` for some `z'` in the `χ`-weight space of weight `i` of `Lie(G₀)`. It does so by
averaging over `μ_m` and taking the component of weight `i`. This gives the second conclusion.

## The unconditional theorem

`gradedAssociatedCocharacter` applies the implication to two proofs from the Library:

- `adjointExpansionReduction adjointUnipotentExpansionStatement associatedCocharacterData
  ambientBracketSurjectivity : FixedNegativeCentralizerCocharacterStatement`. Here
  `adjointExpansionReduction : AdjointExpansionReductionStatement` (module
  `Langlands.Endoscopy.Weighted.AdjointExpansionReductionProof`) is the implication
  `AdjointUnipotentExpansionStatement → AssociatedCocharacterDataStatement →
  AmbientBracketSurjectivityStatement → FixedNegativeCentralizerCocharacterStatement`. The three
  arguments come from the modules `Langlands.Endoscopy.Weighted.AdjointUnipotentExpansionProof`,
  `Langlands.Endoscopy.Weighted.AssociatedCocharacterDataProof` and
  `Langlands.Endoscopy.Weighted.AmbientBracketDuality`.
- `ambientBracketSurjectivity : AmbientBracketSurjectivityStatement` (module
  `Langlands.Endoscopy.Weighted.AmbientBracketDuality`). It is derived there from the
  Killing-form pairing `invariantWeightPairing`.

## Relation to the source

The source is Waldspurger, *Endoscopie et changement de caractéristique* (source
`waldspurger-endoscopie-changement-caracteristique-preprint`), proof of Lemme 2.9.2,
pp. 26–27. There the grading comes from an `sl₂`-triple `(X, H, Y)` with `H` in the grade `0`,
and the surjectivity of `ad X` comes from the representation theory of `sl₂`. Here the grading
comes instead from a cocharacter of the fixed group, as in the theory of associated
cocharacters in good characteristic. See Jantzen, *Nilpotent orbits in representation theory*
(source `jantzen-2004-nilpotent-orbits-lie-theory`), §5, and McNinch, *Nilpotent orbits over
ground fields of good characteristic* (source `mcninch-2004-nilpotent-orbits-ground-fields-v2`),
(5.1). The surjectivity comes from the centralizer condition, by duality.
