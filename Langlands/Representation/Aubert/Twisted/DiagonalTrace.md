# Diagonal traces in independent universes

`Langlands.FiniteRankEnd.trace_eq_sum_of_resolution'` takes a finite family
of linear maps `j_i` and `q_i` whose composites `j_i ∘ q_i` sum to the
identity. For a finite-rank endomorphism `T`, it writes `T` as the sum
of `j_i ∘ q_i ∘ T` and uses cyclicity of the finite-rank trace to obtain
the sum of the traces of `q_i ∘ T ∘ j_i`. The spaces on which the
diagonal blocks act may live in a different universe from the ambient
space. Cyclicity applies across these universes. This permits the ambient
space to be a product indexed by a finite type in a larger universe.

`Langlands.Aubert.Twisted.twistedDistribution_eq_sum_diagonal` applies this
formula to the integrated action composed with the twisting map, using
equivariant `j_i` and `q_i`. The projections commute with the integrated
action, so the summands are the twisted distributions on the constituent
spaces for the diagonal maps of the twisting operator.

In [the twisted induction–Jacquet complex](IndexTwoCharacter.md), each degree is a finite product indexed by subsets of simple roots. Its universe can exceed that of its terms.
