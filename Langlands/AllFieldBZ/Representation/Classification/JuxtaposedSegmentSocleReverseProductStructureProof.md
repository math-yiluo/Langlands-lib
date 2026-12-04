# The two-factor filtration for juxtaposed segments

`juxtaposedSegmentSocleReverseProductStructure` proves
`JuxtaposedSegmentSocleReverseProductStructure.{uF,uV} F T` for every
nonarchimedean local field package `F` and its topological data `T`. This is
the juxtaposed case of Zelevinsky, *Induced representations of reductive
\(p\)-adic groups II. On irreducible representations of \(\mathrm{GL}(n)\)*
(1980), Proposition 4.6, step (1), pp. 185–186.

For a two-segment datum `d` with segment socles whose segment `Δ'` (index `1`)
precedes and is juxtaposed with `Δ` (index `0`), the theorem supplies the union
`U`, the empty intersection, a one-segment datum `e` with socle `⟨U⟩`, the
irreducibility of `e.induced`, and a two-step filtration of
`⟨Δ⟩ × ⟨Δ'⟩ = d.induced` with simple factors: the top grade is equivalent to
`e.induced`, the bottom grade is not, and every irreducible subrepresentation is
the bottom step.

## Proof

**The union.** The linkage part of `IsJuxtaposed` gives a union segment `U`, and
disjointness of the supports makes the intersection empty, so
`Δ.IsUnionIntersectionReplacement Δ' U none`. The published
`QuotientHom.juxtaposed_union_coordinates` shows that `U` starts at the base
`ρ` of `Δ'`, has length `q + l` (with `q, l` the lengths of `Δ` and `Δ'`), and
that `Δ` starts at `ν^l ρ`; `QuotientHom.eq_of_base_length` identifies `U` with
the segment `⟨ρ, q + l⟩`. The degree is then `(q + l) * ρ.rank`.

**The quotient map.** `segmentSocleExistence` supplies a socle `π` of `U`, and
`e` is the one-segment datum with block `π`.
`SegmentProductOrderedAssembly.singletonIso` identifies `e.induced` with `π`, so
`e.induced` is irreducible. The published
`linkedSegmentSocleReverseProductQuotientHom` gives a nonzero map
`d.induced → e.induced`; in the juxtaposed case its proof uses the surjection
`QuotientHom.exists_surjection_to_juxtaposed_union` from the decreasing
induction of `U`. Since `e.induced` is irreducible, the range of the nonzero map
is everything, so the map is surjective.

**Jacquet data.** `TwoSegmentShuffle.twoSegmentSocleShuffleJacquet`, applied to
the published `segmentFullJacquet`, gives the shuffle count of the normalized
Jacquet module of `d.induced` along `BlockShape.uniform (q + l) ρ.rank`. The
same full Jacquet formula, through `TwoSegmentShuffle.segment_jacquet_equiv`,
identifies the Jacquet module of `π` with the identity shuffle tensor
(`shuffleExponent_idShuffle`).

**Uniqueness and separation.** `eq_of_ne_bot_of_ne_top_induced` of
`JuxtaposedUniqueProperSub` shows that `d.induced` has at most one nonzero
proper subrepresentation. `not_nonempty_equiv_of_ne_bot` of the same module
shows that no nonzero subrepresentation is equivalent to `π`. The helper modules
`JuxtaposedSwapLifting`, `JuxtaposedShuffleInducedIso`,
`JuxtaposedInitialEmbedding`, `JuxtaposedShuffleDistinct`,
`JuxtaposedJacquetImage`, `JuxtaposedJacquetPositivity` and
`JuxtaposedJacquetCover` prove the inputs of these two results: the swaps of
nonadjacent twists, the embedding into the initial shuffle induction, the
multiplicity one of shuffle tensors, and the behaviour of Jacquet images of
subrepresentations.

**The filtration.** The private lemma `filtration_of_surjection` takes a
surjection `f : ρ → σ` onto an irreducible `σ` such that any two nonzero proper
subrepresentations of `ρ` are equal and no nonzero subrepresentation is
equivalent to `σ`. Its kernel `K` is proper because `f ≠ 0`, and nonzero
because otherwise `f` would be an equivalence of `ρ = ⊤` with `σ`. As the only
nonzero proper subrepresentation, `K` is covered by `⊤` and covers `⊥`, so
`LengthTwo.twoStep K` has simple factors (`LengthTwo.twoStep_hasSimpleFactors`).
`MultiplicityAdditivityProof.two_step_equivs` identifies the bottom grade with
`K` and the top grade with `σ`. The bottom grade is not equivalent to `σ` by
the separation hypothesis, and every irreducible subrepresentation is nonzero
and proper, hence equal to `K`. The theorem applies this lemma to the
surjection `d.induced → e.induced → π` and transports the grade equivalences
back from `π` to `e.induced`.
