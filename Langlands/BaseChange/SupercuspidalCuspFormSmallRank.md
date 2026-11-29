# Cusp-form pseudo-coefficients in ranks zero and one

`SupercuspidalCuspFormSmallRankStatement` gives the four conclusions of
`SupercuspidalCuspFormStatement` for `n ≤ 1`. It uses an irreducible admissible complex
representation with a specified central character, a Haar measure on `GL_n(F)`, and the
topological and Borel structure required for the integrated action. It applies to
nonarchimedean local fields in either characteristic. The proof is
`exists_supercuspidalCuspForm_of_rank_le_one`.

This is an elementary specialization of the cusp-form construction to groups that equal
their center. `GL_0(F)` is a singleton by matrix extensionality, and `GL_1(F)` is abelian by
`glCentralizer_rankOne`. For a nonzero vector `v` in an irreducible representation with
central character `χ`, each group element acts on `v` by a scalar prescribed by `χ`.
`span_range_orbit_eq_top` then makes the line through `v` the whole space. Any other
irreducible representation with central character `χ` is likewise one-dimensional, so a
linear isomorphism between the two spaces intertwines the actions. This disposes of both
trace-vanishing clauses, including the one for representations without a temperedness
hypothesis.

Smoothness gives an open subgroup fixing `v`, and `LocalFieldTopology.generalLinear_compactOpen`
gives a compact open subgroup `K` inside it. Since `v` spans, the integrated action of the
normalized indicator of `K` is the identity by `heckeAction_normalizedIndicator_of_fixed`.
Its trace is `1`. `hasVanishingConstantTerms_of_le_one` supplies the constant-term
condition, since there are no proper block parabolics.

Take `K` as the neighborhood of `1`. At each `γ ∈ K` the test function has value
`1 / μ(K)`. Every `γ` is central, so the left quotient by its centralizer is a singleton
and the orbit function is constant there. Compatibility gives a regular nonzero quotient
measure, with finite positive mass on this compact singleton. The orbital integral is
that mass times `1 / μ(K)` and is nonzero. The proof applies this argument in both ranks
without needing a regular elliptic element to exist in rank zero.
