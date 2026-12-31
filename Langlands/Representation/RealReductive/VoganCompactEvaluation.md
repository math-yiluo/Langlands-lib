# Separation by the compact Lie action

The compact-picture evaluation functional in `VoganInducingMultiplicity`
separates vectors by their compact translates. For a connected real
reductive group the same holds for the compact Lie action.

`compactPair_oneParameter` uses connectedness of the maximal compact from
the Cartan decomposition. The exponential theorem for compact linear
groups then writes any compact element as an exponential. As in
`CartanTraceDifferential`, pull its logarithm back to the real compact
Lie algebra to obtain a one-parameter subgroup with the required tangent.

`CharacterEvaluation.separates_cyclic` restricts the pair action to the
compact pair. By `group_stable_of_lie_stable` the cyclic Lie submodule
contains all the compact translates of its generator. If evaluation
vanishes on the submodule, separation forces the generator to vanish.
