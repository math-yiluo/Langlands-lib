# Isolation by spherical Hecke words

`kpTraceWordComparison` compares a family indexed by supported linear cuspidal classes with a second family of Satake parameters. Each word in the standard operators at places outside the exceptional set and their adjoints must give convergent sums with the same value. This includes the empty word. For each standard operator the second family must have uniformly bounded eigenvalues on the support of its weights.

`kpTraceWordComparison.fiber` computes the sum of the second weights over the fibre of any chosen linear class. It equals the linear weight of that class. This is a specialization of `BoundedWordMoments.fibre` to the parameters of `kpTraceSatakeFamily`. The proof uses the disjoint union with negated linear weights and gives every zero-weight term on the second side the parameters of the chosen class. This preserves all moments. The linear parameters satisfy the integral bound by `KPUnitarySatakeParameter.bound_star`, so the combined family has bounded coordinates. The fibre sum vanishes by the word moment theorem. Injectivity of `heckeLetters` and `kpTraceLinearIndex.injective` reduce the linear part to one term. The replacement at zero weights also leaves the desired fibre sum unchanged.

The second family needs no unitarizable linear realization. The identity of the word traces is a hypothesis.
